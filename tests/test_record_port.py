"""Compare generated record handlers to the live dispatch plan and independent cases."""
from pathlib import Path
import json
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PORT/"tools"), str(PORT/"lean_core")]
from port_cli import lower


def refuses(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("unsupported record semantics accepted")


def independent():
    constants = """
namespace Fault
def magic : UInt64 := 141
def distinct : UInt64 := 142
def wrongKey : UInt64 := 143
def open : UInt64 := 144
end Fault
def CELLS : UInt64 := 3
"""
    schema = """
svm_struct Team marker "TEAM" error Fault.magic where
  | revision : u32 @ 4
svm_struct Ledger marker "BOOK" error Fault.magic where
  | count : u32 @ 4
  | member : pubkey @ 8
  | group : pubkey @ 40
svm_struct Cell unmarked where
  | balance : u64 @ 0
@[reducible] def Ledger.accountSize : UInt64 := Ledger.size + Cell.size * CELLS
"""
    dispatcher = """
import Demo.Create
import Demo.Finish
namespace Demo
def Create.add (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly fresh LeanSVM.getClockSlot 1 input
def Finish.take (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly take LeanSVM.getClockSlot 1 input
def rows : OpcodeRows := [(45, Create.add), (47, Finish.take)]
def program (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)
end Demo
"""
    create = """
namespace Demo.Create
accounts Make := team, ledger, user
structure Data where (signer parent : Pubkey)
@[inline] def freshSpec : AccountSpec (Fin Make.count) where
  writable := true signer := true owner := .program minSize := Ledger.accountSize
  exactSize := some Ledger.accountSize tag := some (0, 0) errTag := Err.accountAlreadyInitialized
@[inline] def store (pair : Data) : Writes :=
  Writes.putZeroWords Ledger.size ((Ledger.accountSize - Ledger.size) / 8) <|
  Ledger.init { (default : Ledger) with group := pair.parent, member := pair.signer }
open Make in
@[inline] def fresh (_ : UInt64) : Handler 1 (Fin Make.count) 1 Data Unit where
  targets := fun _ => ledger
  specs := [(team, Team.account {}), (ledger, freshSpec), (user, { signer := true })]
  errAlias := Fault.distinct
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    return ⟨← readKey user, ← readKey team⟩
  compute := fun _ _ => pure ()
  fields := fun _ val _ _ => store val
  event := fun _ when_ _ => ⟨45, when_, 0, 0, 0⟩
end Demo.Create
"""
    errors = dict(entry=1,alias=142,instruction=30,rent=31,size=32,used=33,overflow=34)
    config = dict(family="record",program="enroll",roles=dict(team="team",ledger="book",user="owner"),
                  fields=dict(group="parent",member="holder"),gaps=dict(body="extra"),errors=errors)
    def generate(raw):
        return lower(raw,schema,constants,config,dispatcher=dispatcher)
    generated = generate(create)
    assert "require data_len(book) == 96 else 32" in generated
    assert "book.holder = owner.key\nbook.parent = team.key\nzero_tail(book)" in generated
    assert "book.holder = team.key" in generate(create.replace("readKey user","readKey team"))
    for mutation in (create.replace("signer := true","signer := false"),
                     create.replace(" / 8"," / 4"),create.replace("some (0, 0)","some (0, 1)")):
        refuses(lambda: generate(mutation))

    finish = """
namespace Demo.Finish
accounts Give := ref, pay
open Give in
@[inline] def raw (_ : UInt64) : Handler 1 (Fin Give.count) 1 Unit Unit where
  targets := fun _ => ref
  specs := [(ref, Team.account { writable := true }), (pay, { writable := true })]
  errAlias := Fault.distinct
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Team.q.refund ref) (.account pay)) Fault.wrongKey
    check ((← Team.q.revision ref) == 3) Fault.open
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ when_ _ => ⟨47, when_, 0, 0, 0⟩
@[inline] def take (t : UInt64) : Handler 1 (Fin Give.count) 1 Unit Unit :=
  (raw t).closes 0 Give.pay
end Demo.Finish
"""
    schema = schema.replace("  | revision : u32 @ 4", "  | revision : u32 @ 4\n  | refund : pubkey @ 8")
    config = dict(family="record",program="finish",roles=dict(ref="team",pay="owner"),
                  fields=dict(refund="refund",revision="version"),gaps={},signer=False,errors=errors)
    generated = generate(finish)
    assert "require tag == 47 else 30" in generated
    assert "require team.version == 3 else 144" in generated
    assert "close(team, owner, public_refund(team.refund))" in generated
    refuses(lambda: lower(finish,schema,constants,config,dispatcher=dispatcher,linked_selector=46))
    for mutation in (finish.replace("Give.pay","Give.ref"), finish.replace("Writes.nil","Writes.transfer"),
                     finish.replace("(.account pay)", "(.account ref)")):
        refuses(lambda: generate(mutation))


def main(reference, out):
    independent()
    import integrated
    routes, _ = integrated.plan()
    records = reference/"Percolator/Records.lean"
    constants = reference/"Percolator/Layout.lean"
    dispatcher = reference/"Percolator/Core/Program.lean"
    out.mkdir(exist_ok=True,parents=True)
    for opcode, name, profile, target in (
            (5,"NewPortfolio","create","new_portfolio"),
            (19,"ClosePortfolio","close-account","close_portfolio"),
            (26,"CloseMarket","close-market","close_market")):
        handler = reference/f"Percolator/Core/Impl/{name}.lean"
        abi = PORT/f"lean_core/port-{profile}-profile.json"
        output = out/f"{target}.root"
        linked = ["--linked-selector",str(opcode)] if opcode != 5 else []
        subprocess.run([sys.executable,"-I",str(PORT/"tools/port_cli.py"),str(handler),
                        "--dispatcher",str(dispatcher),"--records",str(records),"--constants",str(constants),
                        "--profile",str(abi),*linked,"-o",str(output)],check=True)
        generated = output.read_text()
        source, = [s for tag,s in routes if tag==opcode]
        assert source == (PORT/f"lean_core/{target}.root").read_text()
        # The hand-authored close has two explanatory comment lines.
        assert generated == "".join(l for l in source.splitlines(True) if not l.lstrip().startswith("#")), generated
        from rb import ir
        assert ir.encode_typed(generated)[0] == ir.encode_typed(source)[0]
        if opcode==19:
            raw = handler.read_text()
            for old,new in [("placeOff 7","placeOff 6"),("p7 == 0","p7 == 1"),("signer := true, ","")]:
                mutated = raw.replace(old,new)
                assert mutated != raw
                refuses(lambda: lower(mutated,records.read_text(),constants.read_text(),json.loads(abi.read_text()),
                                      dispatcher=dispatcher.read_text(),linked_selector=opcode))
        print("CLI record lowering matched dispatch route and typed IR",opcode,name,flush=True)
    print("Independent registration and refund controls passed. No ELF proof credit.")


if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
