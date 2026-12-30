"""Independent fixture for the first strict source-to-source lowering."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from port_cli import lower

RECORDS = """
svm_struct Cabinet marker "CABN" error Fault.marker where
  | version : u32 @ 4
  | administrator : pubkey @ 8
  | delegate : pubkey @ 40

svm_struct Cell unmarked where
  | counter : u64 @ 0

@[reducible] def Cabinet.accountSize : UInt64 := Cabinet.size + Cell.size * COUNT
"""
CONSTANTS = """
def COUNT : UInt64 := 2
namespace Fault
def marker : UInt64 := 150
def duplicate : UInt64 := 151
def authority : UInt64 := 152
end Fault
"""
HANDLER = """
namespace Example
accounts Roles := cabinet, admin, next
open Roles in
@[inline] def replaceDelegate (_ : UInt64) : Handler 1 (Fin Roles.count) 1 Pubkey Unit where
  targets := fun _ => cabinet
  specs := [(cabinet, Cabinet.accountOf Cabinet.accountSize { writable := true }), (admin, { signer := true })]
  errAlias := Fault.duplicate
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Cabinet.q.administrator cabinet) (.account admin)) Fault.authority
    readKey next
  compute := fun _ _ => Pure.pure ()
  fields := fun _ key _ _ => Cabinet.set [.delegate key]
  event := fun _ slot _ => ⟨31, slot, 0, 0, 0⟩
def replaceEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly replaceDelegate LeanSVM.getClockSlot 1 input
end Example
"""
PROFILE = dict(program="replace_delegate", roles=dict(cabinet="cabinet", admin="admin", next="candidate"),
               fields={}, tail="cells", alias_symbol="Fault.duplicate", alias_code=151,
               instruction_error=30, rent_error=31)


def main(path):
    output = lower(HANDLER, RECORDS, CONSTANTS, PROFILE)
    magic = int.from_bytes(b"CABN", "little")
    expected = f"""program replace_delegate
checked integers
input tag:u8
account cabinet mut owned magic:u32 version:u32 administrator:pubkey delegate:pubkey cells:opaque16
account admin signer
account candidate
require tag == 31 else 30
require cabinet.lamports != 0 else 31
require cabinet.magic == {magic} else 150
require cabinet.administrator == admin.key else 152
cabinet.delegate = candidate.key
let now:u64 = clock_slot()
log64(31, now, 0, 0, 0)
accept
"""
    assert output == expected, output
    for changed in (HANDLER.replace("Pure.pure ()", "otherCompute ()"),
                    HANDLER.replace("event := fun _ slot _ => ⟨31", "event := fun _ slot _ => ⟨31, 9"),
                    HANDLER.replace("← ixLen) == 1", "← ixLen) == 2")):
        try:
            lower(changed, RECORDS, CONSTANTS, PROFILE)
        except ValueError:
            pass
        else:
            raise AssertionError("unsupported semantics lowered")
    path.write_text(output, encoding="utf8")
    print("Independent DSL source emitted; unsupported forms rejected")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
