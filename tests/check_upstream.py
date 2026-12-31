"""Compare two specific upstream snapshots and exercise new scalar decisions.

This inventory is deliberately separate from the linked Core build. It cannot
reuse the baseline ELF or certify handlers that changed in the newer snapshot.
"""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),str(HERE.parent/"tools")]
from port_cli import clean, records
from port_offer_scalar import OfferRecords
from port_project import rows, digest
from test_offer_scalar import execute


BASE = "c181504fb2c70973228c80f42039c1ab40f8b41e"
CANDIDATE = "abe5eed176d2a18e48cf4c430c3c76d571fc74ee"


def snapshot(root,expected):
    revision = subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
    assert revision==expected,(revision,expected)
    subprocess.run(["git","-C",str(root),"diff","--exit-code","HEAD","--","Percolator"],check=True)
    source = root/"Percolator"
    table = rows((source/"Core/Program.lean").read_text(),(source/"Layout.lean").read_text())
    files = {str(p.relative_to(source)):p.read_text() for group in ("Core/Impl","Core/Compiled")
             for p in (source/group).rglob("*.lean")}
    files.update({f:(source/f).read_text() for f in ("Layout.lean","Records.lean","Core/Program.lean")})
    return table,files


def inspect_close(files):
    def normalized(path):
        return " ".join(clean(files[path]).split())
    wrapper = normalized("Core/Program.lean")
    assert "def Impl.ClosePortfolio.closeEmptiedEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly closeEmptied LeanSVM.getClockSlot 1 input" in wrapper
    source = normalized("Core/Impl/ClosePortfolio.lean")
    assert "accounts CloseEmptied := pfl, taker " in source
    before,sep,body = source.partition("open CloseEmptied in ")
    assert sep and before.count("def noPlaceTaken ")==1
    assert "signer" not in body and "same " not in body
    for clause in (
        "specs := [(pfl, Portfolio.accountOf Portfolio.accountSize { writable := true }), (taker, { writable := true })]",
        "distinct := [(pfl, taker), (taker, pfl)] errAlias := PErr.aliasedAccounts",
        "check ((← ixLen) == 1) Err.invalidInstructionData",
        "check ((← Portfolio.q.bankrupt pfl) == 1) PErr.nonzeroState",
        "check (← noPlaceTaken pfl) PErr.nonzeroState",
        "event := fun _ slot _ => ⟨27, slot, 0, 0, 0⟩",
        "(closeEmptiedBase now).closes 0 CloseEmptied.taker",
    ):
        assert body.count(clause)==1,clause
    zeros = ["capital","totalLockedMm","totalMm","totalIm"]
    assert "check ("+" && ".join(f"(← Portfolio.q.{n} pfl) == 0" for n in zeros)+") PErr.nonzeroState" in body
    reads = " ".join(f"let p{i} ← Rec.Leg.qAt.active i (Rec.Portfolio.placeOff {i})" for i in range(8))
    assert reads+" return "+" && ".join(f"p{i} == 0" for i in range(8)) in before
    return dict(record="Portfolio",beneficiary="taker",signer=False,distinct=True,bankrupt=1,
                zero_fields=zeros,empty_slots=8,generated=False,linked=False,
                policy="Any distinct writable taker. Generation requires the opt-in public bounty profile and is tested separately.")


def decisions(files):
    src = [files["Core/Impl/"+f+".lean"] for f in ("Settle","Portfolio","PortfolioWalk")]
    def callback(name):
        emitter = OfferRecords(src,files["Layout.lean"])
        args = emitter.bindings(name)
        def flatten(v):
            if isinstance(v,dict):
                for item in v.values():
                    yield from flatten(item)
            else:
                yield v
        defaults = dict.fromkeys(flatten(args),0)
        result = emitter.call(name,list(args.values()))
        def run(**words):
            assert words.keys()<=defaults.keys(),words.keys()-defaults.keys()
            return execute((emitter.lines,result),{**defaults,**words})
        return run,digest("\n".join(emitter.lines)+"\n"+result)
    thin,h1 = callback("Portfolio.thin")
    # Upstream core_close_thin_tests.rs uses ten contracts at 90.4 and a 0.5% fee.
    # Equality at 4.52 fails the strict comparison. A zero lock always qualifies.
    size = 10_000_000
    price = 90_400_000
    cases = [(0,0,1),(4_000_000,50,1),(4_519_999,50,1),(4_520_000,50,0),(1,0,0)]
    for lock,rate,expected in cases:
        assert thin(mark=price,contracts=size,rate=rate,lock=lock)==expected
    spent,h2 = callback("PortfolioWalk.spent")
    v = dict(now=104,m_last=100,m_maxAge=4,m_rate=50,m_p_terms_mark=price,l_side=1,
             q_terms_mark=price,q_trader_cash=4_000_000,q_trader_units=size,
             q_side_units=size,q_side_contracts=size)
    assert spent(**v)==1
    reject = dict(now=105,m_status=1,l_side=0,q_trader_unpaid=1,q_debt=1,q_trader_cash=4_520_000)
    for key,value in reject.items():
        assert spent(**{**v,key:value})==0,key
    return {"Portfolio.thin":dict(fragment_sha256=h1,cases=len(cases)),
            "PortfolioWalk.spent":dict(fragment_sha256=h2,cases=1+len(reject))}


def main(baseline,candidate,output=None):
    original,a = snapshot(baseline,BASE)
    current,b = snapshot(candidate,CANDIDATE)
    assert len(original)==23 and len(current)==24
    assert current.keys()-original.keys()=={27}
    assert all(current.get(tag)==row for tag,row in original.items())
    assert current[27]==dict(operation="IxOp.closeEmptied",entry="ClosePortfolio.closeEmptiedEntry",generated=False)
    assert a.keys()==b.keys()
    changed = {k for k in a if a[k]!=b[k]}
    expected = {"Core/Impl/"+n+".lean" for n in
                ("ClosePortfolio","Deposit","Portfolio","PortfolioWalk","WithdrawCollateral")}
    assert changed==expected|{"Layout.lean","Records.lean","Core/Program.lean","Core/Compiled/Portfolio.lean"},changed
    old,new = [records(clean(x["Records.lean"])) for x in (a,b)]
    assert old["Portfolio"][2][1]==("reserved","u32",4)
    old["Portfolio"][2][1] = ("bankrupt","u32",4)
    assert old==new
    source = {path:" ".join(clean(b[path]).split()) for path in changed}
    assert "Portfolio.cleanWord : UInt64 := Portfolio.marker.toUInt64" in source["Records.lean"]
    assert "Portfolio.bankruptWord : UInt64 := Portfolio.cleanWord ||| ((1 : UInt64) <<< 32)" in source["Records.lean"]
    for n in ("Deposit","WithdrawCollateral"):
        assert source["Core/Impl/"+n+".lean"].count("(.put 0 Rec.Portfolio.cleanWord .nil)")==1
    walk = source["Core/Impl/PortfolioWalk.lean"]
    for phrase in (
        "rate := least (← View.u64 Rec.Market.liqFeeBpsOff) (← View.u64 Rec.Market.maxMoveBpsOff)",
        "Scalar.require (s.a ≤ s.b) PErr.positionHealthy",
        "let thinLock ← spent s.d m l q",
        "let buffer ← checkedAdd q.rest.buffer q.trader.cash",
        "Scalar.ite (q.debt == 0 && !c.terms.active)",
        "condWrites (s.c != 0) (.put 0 Rec.Portfolio.bankruptWord next) next",
    ):
        assert phrase in walk,phrase
    report = dict(baseline=BASE,candidate=CANDIDATE,baseline_count=len(original),candidate_count=len(current),
                  dispatcher={k:dict(operation=r["operation"],entry=r["entry"]) for k,r in current.items()},
                  added=[27],changed_runtime_files={p:dict(before=digest(a[p]),after=digest(b[p])) for p in sorted(changed)},
                  header=dict(field="Portfolio.bankrupt",offset=4,width=4,clear=[6,7],conditional_set=[12]),
                  closeEmptied=inspect_close(b),scalar_checks=decisions(b),linked_to_candidate=False,
                  formal_equivalence=False)
    payload = json.dumps(report,indent=2)+"\n"
    if output:
        output.parent.mkdir(parents=True,exist_ok=True)
        output.write_text(payload)
    print(payload)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
