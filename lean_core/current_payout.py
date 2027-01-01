"""Check the current bankruptcy-buffer withdrawal from the generated source.

Model the seven distinct, well-formed roles of Audit.PotPayout, including
the signature and payment operands. Assume the loader checks the exact roles,
data lengths, owners and writable flags, the stored PDA is valid, the clock
and setup are available, and funded classic SPL transfers execute as specified.
Check native admission in both directions. In the pre-CPI specialization
the vault can fund any word and the receiver is empty. At commit, include
both token balance guards. The empty-market consequence needs
the Exact.Counted and Limits invariants.
This does not prove reachability, compilation or execution of the linked ELF.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"tools"), os.environ["ROOTBIT_HOME"]]
from backing_invariants import MAX, products, prove, require, words
from port_cli import clean, numeric_constant, records
from port_guarded import lower_guarded
from source_payout import POTS, Payout, specification, verify, witness

OLD = "abe5eed176d2a18e48cf4c430c3c76d571fc74ee"
NEW = "be20f92b596b5ed8779714cc9aa4f4eb62838234"
HANDLER = "Percolator/Core/Impl/PotPayout.lean"
SUPPORT = "Percolator/Core/Impl/Settle.lean"
SCHEMA = "Percolator/Records.lean"
CONSTANTS = "Percolator/Layout.lean"
DISPATCH = "Percolator/Core/Program.lean"


def digest(data):
    return sha256(data).hexdigest()


def pinned(folder, path):
    raw = (folder/path).read_bytes()
    require(raw == subprocess.check_output(["git","-C",str(folder),"show","HEAD:" + path]), path)
    return raw


def no_positions():
    # Exact.Counted counts only non-flat legs, and sums raw units separately
    # for each side. Prove the zero-count consequence on any finite list,
    # including flat positions that still own a positive claim.
    n, l, s, side, raw = z.Ints("count longs shorts side raw")
    def inv(count, left, right):
        return z.And(count >= 0, left >= 0, right >= 0,
                     z.Implies(count == 0, z.And(left == 0, right == 0)))
    prove("25 Counted empty list", z.BoolVal(True), inv(0, 0, 0))
    prove("25 Counted additional leg", z.And(inv(n,l,s), words(side,raw)),
          inv(n + z.If(side == 0,0,1), l + z.If(side == 1,raw,0), s + z.If(side == 2,raw,0)))
    a,b,price,rate,held = z.Ints("oi_long oi_short mark rate bankruptcy_buffer")
    domain = z.And(inv(n,l,s), n == 0, words(a,b,price,rate,held), a <= l, b <= s)
    # Open interest is no larger than the corresponding units by Limits.
    prove("25 no contracts or outstanding units at zero count", domain,
          z.And(a == 0, b == 0, l == 0, s == 0))
    worth = -((-(z.If(a >= b,a,b) * price)) / 1_000_000)
    share = -((-(worth * rate)) / 10_000)
    uncleared = z.Or(z.And(a == 0, l != 0), z.And(b == 0, s != 0))
    prove("25 NothingAskedWithoutPositions under Counted and Limits", domain,
          z.If(uncleared,held,share) == 0, "QF_NIA")


def check_change(source):
    p = Payout(source)
    domain, allowed, _, _, amount = specification(p,25,full_buffer_if_uncleared=True)
    _, old_allowed, _, _, _ = specification(p,25)
    m = lambda at: p.before["market",at,8]
    long = z.And(m(320) == 0, m(336) != 0)
    short = z.And(m(328) == 0, m(344) != 0)
    # Independent characterization of the exact change from the old rule.
    prove("25 only the uncleared cases change", domain,
          (p.ok == z.And(old_allowed, z.Not(long), z.Not(short))))
    prove("25 exact minimum and full lock agree", domain, p.ok == allowed)
    prove("25 both sides cleared permit the same calls as before",
          z.And(domain, z.Not(long), z.Not(short)), p.ok == old_allowed)

    # Reachable arithmetic witnesses for the policy boundary. No assumption
    # that these independently seeded records arose from a particular trace.
    boundary = z.And(domain,old_allowed,amount == 1,m(392) == 1,
                     m(320) == 0,m(328) == 0,m(464) == 0,m(280) == 1_000_000,
                     p.products[0][0] == 0,p.products[1][0] == 0)
    witness("25 final clearance releases the whole pot",boundary,m(336)==0,m(344)==0,p.ok)
    for at, other, name in ((336,344,"long_raw"),(344,336,"short_raw")):
        case = z.And(boundary,m(at)==1,m(other)==0)
        witness("25 sole uncleared side blocks even a zero share " + name,case,z.Not(p.ok))
        target = "if market." + name + " != 0"
        require(source.count(target)==1,"missing comparison " + name)
        # A broken predicate on either side must miss a genuine refusal.
        mutant = Payout(source.replace(target,target.replace("!=", "==")))
        witness("25 MUTATION REJECTED " + name,case,z.Not(p.ok),mutant.ok)
    no_positions()


def payout_contract(project, tag, source):
    from rootbit_observations import observations
    from source_market import fits
    p = Payout(source)
    domain, _, _, _, _ = specification(p, tag, full_buffer_if_uncleared=tag==25)
    key_at, pot_at = POTS[tag]
    location = ("market", pot_at, 8)
    vault, dest = z.Ints("payout_vault payout_destination")
    paid = p.payload[1]
    zero = z.IntVal(0)
    label = "PotPayout "+str(tag)

    # The decoded signer bit is symbolic. The signer declaration in the
    # specification alone is fixed by rb.verify and cannot test refusal.
    args = {
        "route":z.IntVal(tag), "tag":p.ix[0,1], "asked":p.ix[1,8],
        "signer_bit":z.If(p.signed,1,0),
        **{r+"_sol":p.meta[r]["lamports"] for r in ("dex","market","destination","vault")},
        "dex_marker":p.before["dex",0,4], "market_marker":p.before["market",0,4],
        "dex_key":p.meta["dex"]["key"], "market_dex":p.before["market",16,32],
        "nominated":p.before["market",key_at,32], "zero_key":zero,
        "mint_key":p.meta["mint"]["key"], "quote":p.before["dex",8,32],
        "vault_key":p.meta["vault"]["key"], "stored_vault":p.before["dex",40,32],
        "authority.key":p.meta["authority"]["key"], "balances.key":p.meta["market"]["key"],
        "balances.pot":p.before[location], "balances.vault":vault, "balances.received":dest,
    }
    # Split the two quotients into words so the contract can reject
    # overflow. source_payout verifies both operands of each product.
    for op,name,offset,width in (
            (9,"status",4,1),(9,"pool",360,8),(9,"gains",376,8),(9,"lent",384,8),
            (25,"longs",320,8),(25,"shorts",328,8),(25,"long_raw",336,8),
            (25,"short_raw",344,8)):
        args[name] = p.before["market",offset,width] if tag==op else zero
    first,second = zero,zero
    if tag==9:
        first,second = (item[0]/10000 for item in p.products)
    elif tag==25:
        first = (p.products[0][0]+999999)/1000000
        # The second product is unconstrained if the first quotient
        # overflows. Its value is not read in that case.
        second = z.If(first<=MAX,(p.products[1][0]+9999)/10000,0)
    for name,value in (("first",first),("second",second)):
        upper = value/(MAX+1)
        lower = value-upper*(MAX+1)
        prove(label+" "+name+" quotient limbs",domain,z.And(
              fits(upper,8),fits(lower,8),value==upper*(MAX+1)+lower,
              (upper==0)==(value<=MAX)))
        args[name+"_hi"],args[name+"_lo"] = upper,lower

    # Compare every input before assuming success. A maximum vault and
    # zero destination remove both token constraints for any valid amount,
    # so this same iff includes the complete decoded pre-CPI decision.
    typed = z.And(domain,fits(vault,8),fits(dest,8))
    commit = z.And(p.ok,paid<=vault,dest+paid<=MAX)
    pre = z.substitute(commit,(vault,z.IntVal(MAX)),(dest,zero))
    prove(label+" pre-CPI specialization",domain,pre==p.ok)
    signed = z.substitute(p.ok,(p.signed,z.BoolVal(True)))
    witness(label+" refusal for missing signature only",typed,vault==MAX,dest==0,
            signed,z.Not(p.signed),z.Not(commit))
    witness(label+" insufficient vault",typed,p.ok,vault==0,dest==0,z.Not(commit))
    witness(label+" destination overflow",typed,p.ok,vault==MAX,dest==MAX,z.Not(commit))
    return observations(project, "pot_payout", 4, args,
        {"balances.pot": p.after[location], "balances.vault": vault-paid, "balances.received": dest+paid},
        "authority", z.And(typed,commit), label, admission=(typed,commit))


def main(old, new, project):
    from current_core import CURRENT_COMPILER
    import rb
    compiler = Path(os.environ["ROOTBIT_HOME"]).resolve()
    require(compiler in Path(rb.__file__).resolve().parents, "compiler import")
    for root, ref in ((old,OLD),(new,NEW),(compiler,CURRENT_COMPILER)):
        require(subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()==ref,
                "unexpected reference " + str(root))
    meta = json.loads((project/"build.json").read_bytes())
    inputs = json.loads((project/"upstream.json").read_bytes())["files"]
    inv = json.loads((project/"inventory.json").read_bytes())
    sha = digest((project/"program.elf").read_bytes())
    require(meta["reference"] == NEW and meta["compiler"] == CURRENT_COMPILER
            and meta["complete"] and not meta["manual"] and inv["complete"] and not inv["missing"]
            and sha == meta["elf_sha256"], "current build required")
    normalized = {}
    for path in (HANDLER,SUPPORT,SCHEMA,CONSTANTS,DISPATCH):
        raw = (project/"normalized"/path).read_bytes()
        require(inputs[path]["original"] == digest(pinned(new,path))
                and inputs[path]["normalized"] == digest(raw), "unbound normalized input " + path)
        normalized[path] = raw.decode()
    for field,path in (("dispatcher",DISPATCH),("records",SCHEMA),("constants",CONSTANTS)):
        require(inv[field+"_sha256"] == inputs[path]["normalized"],field)

    audit = {}
    for path in ("PotPayout","Positions","ExactCounts"):
        name = "Percolator/Core/Audit/" + path + ".lean"
        data = pinned(new,name)
        audit[name] = digest(data)
        if path == "Positions":
            require(b"if Uncleared m then m.bankruptcyBuffer.toNat" in data
                    and b"def Uncleared " not in pinned(old,name), "wrong buffer revision")
    cs = clean(pinned(new,CONSTANTS).decode())
    require(numeric_constant(cs,"IxOp.withdrawBankruptcyBuffer")==25 and
            numeric_constant(cs,"PErr.insufficientFunds")==108, "unexpected constants")
    fields = records(clean(pinned(new,SCHEMA).decode()))["Market"][2]
    for key, kind, at in (("rewardRecipient","pubkey",80),("rewardAccrued","u64",400),
                          ("crossMarginBufferAuth","pubkey",112),("crossMarginBuffer","u64",368),
                          ("crossMarginLent","u64",384),("realizedPool","u64",360),
                          ("totalPosPnl","u64",376),("maxFrontBps","u16",6),
                          ("bankruptcyBufferAuth","pubkey",144),("bankruptcyBuffer","u64",392),
                          ("oiLong","u64",320),("oiShort","u64",328),("rawBasisLong","u64",336),
                          ("rawBasisShort","u64",344),("minBankruptcyBufferBps","u64",464)):
        require((key,kind,at) in fields,"unexpected market layout " + key)
    products()
    hashes, contracts = {}, {}
    for tag, name in ((9,"payout_insurance.root"),(21,"claim_reward.root"),(25,"payout_buffer.root")):
        key = str(tag)
        row = inv["selectors"][key]
        raw = (project/name).read_bytes()
        require(row["generated"] and not row["linked_only"] and row["output"] == name
                and digest(raw) == row["source_sha256"] == meta["bindings"][key]["source"], name)
        if tag == 21:
            require(row["support_sha256"] == inputs[HANDLER]["normalized"], "reward support")
        else:
            require(row["handler_sha256"] == inputs[HANDLER]["normalized"] and
                    row["support_sha256"] == inputs[SUPPORT]["normalized"], "payout handler")
        hashes[key] = digest(raw)
        source = raw.decode()
        verify(source,tag,full_buffer_if_uncleared=tag==25)
        contracts[key] = payout_contract(project, tag, source)
        if tag == 25:
            cfg = json.loads((HERE/"port-guarded-buffer.json").read_bytes())
            layout = cfg["layout"]["mkt"]
            layout["fields"].update(rawBasisLong="long_raw",rawBasisShort="short_raw")
            layout["gaps"]["activeLegs"] = layout["gaps"].pop("rawBasisLong")
            generated = lower_guarded(normalized[HANDLER],normalized[SCHEMA],normalized[CONSTANTS],
                                      cfg,normalized[DISPATCH],normalized[SUPPORT])
            require(generated == source, "unexpected withdrawal lowering")
            check_change(source)
    report = dict(reference=NEW,prior=OLD,compiler=CURRENT_COMPILER,elf_sha256=sha,
                  source_sha256=hashes,contracts=contracts,selectors=[9,21,25],audit_sha256=audit,offsets=POTS,
                  status="proved",scope=__doc__,formal_equivalence=False,
                  admission="decoded pre-CPI via full vault and empty destination, and funded commit",
                  arithmetic="exact quotient limbs at source_payout product cuts",
                  change="25 refuses every positive withdrawal while either side is uncleared",
                  unchanged=[9,21],negative_controls=["long only","short only"])
    (project/"current-payout.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Checked current pot payments, both uncleared sides and last clearance",sha)


if __name__ == "__main__":
    require(__debug__ and len(sys.argv)==4,"expected previous checkout, current checkout and project")
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
