"""Index the upstream human review surface and the exact source inputs to generation.

This is a provenance check. Reading a Lean proposition, checking a field
frame or passing signed examples does not prove that proposition in Rootbit.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from selector_evidence import selector_rows

# Review entry points into the guide, not an exhaustive decomposition of
# composite promises. Toly groups some operations in the same Lean file.
REVIEW = {
    0: ("InitDex","InitDex","Promises"),
    2: ("CreateMarket","CreateMarket","Promises"),
    4: ("NewPrice","Cranks","Price.Works Price.Effect Price.Examples"),
    5: ("NewPortfolio","Cranks","NewPfl.Works NewPfl.Effect NewPfl.Example"),
    6: ("Deposit","PayIn","Promises PromisesNV"),
    7: ("WithdrawCollateral","WithdrawCollateral","Promises"),
    8: ("Deposit","PayIn","Promises PromisesNV"),
    9: ("PotPayout","PotPayout","Promises PromisesNV"),
    10: ("PortfolioWalk","Portfolio","WholePortfolio BrokeIsRefused OneOfThemWorks Examples"),
    11: ("Trade","TradeOp11","Promises PromisesNV"),
    12: ("PortfolioWalk","Portfolio","WholePortfolio ClosesExactlyTheBroke OneOfThemWorks Examples"),
    13: ("ClearPosition","ClearPosition","OnlyIf ItWorks ClosesOnePosition Examples"),
    14: ("StartWindDown","Cranks","WindDown.Works WindDown.Effect WindDown.Example"),
    15: ("TakeoverProgram","Takeover","Promises PromisesNV"),
    16: ("Resolve","Resolve","ResolveCall.OnlyIf ResolveCall.Works ResolveCall.Effect Examples"),
    17: ("Claim","Resolve","ClaimCall.OnlyIf ClaimCall.Works ClaimCall.Effect Examples"),
    19: ("ClosePortfolio","OwnerOps","ClosePfl.OnlyIf ClosePfl.Works ClosePfl.Effect Examples"),
    21: ("ClaimReward","PotPayout","Promises PromisesNV"),
    22: ("SetMatcher","OwnerOps","Matcher.OnlyIf Matcher.Works Matcher.Effect Examples"),
    23: ("TradeWithMatcher","TradeOp23","Promises PromisesNV"),
    24: ("Deposit","PayIn","Promises PromisesNV"),
    25: ("PotPayout","PotPayout","Promises PromisesNV"),
    26: ("CloseMarket","OwnerOps","CloseMkt.OnlyIf CloseMkt.Works CloseMkt.Effect Examples"),
}


def review(lean, report, *, current=False):
    review_rows = selector_rows(lean,current=current)
    specs=REVIEW.copy()
    if current:
        specs[12]=("PortfolioWalk","Portfolio",
                   "WholePortfolio ClosesExactlyWhatGoes HealthyKeepsItsLock OneOfThemWorks Examples")
        specs[27]=("ClosePortfolio","CloseThin","Call.Allowed OnlyIf Works Effect")
    assert review_rows.keys() == specs.keys()
    guide=(lean/"AUDIT.md").read_text().split("<!-- guide -->")[1].split("<!-- end guide -->")[0]
    table={}
    for line in guide.splitlines():
        if m:=re.match(r"^\| (\d+(?:, \d+)*) ",line):
            for tag in map(int,m[1].split(", ")):
                assert tag not in table
                table[tag]=line
    assert table.keys()==specs.keys()

    def document(path):
        return {"path":path,"sha256":sha256((lean/path).read_bytes()).hexdigest()}

    shared=[document("Percolator/Core/Audit/"+key+".lean") for key in ("Program","Headline","Never","Exit")]
    if current:
        from project_candidate import CANDIDATE
        import subprocess
        assert subprocess.check_output(["git","-C",str(lean),"rev-parse","HEAD"],text=True).strip()==CANDIDATE
        project=json.loads((report/"inventory.json").read_text())
        run=json.loads((report/"build.json").read_text())
        image=report/"program.elf"
        assert run["reference"]==CANDIDATE and run["complete"] and not run["manual"]
        assert run["bindings"].keys()==project["selectors"].keys() and not run["formal_equivalence"]
        shared.append(document("Percolator/Core/Audit/CloseThin.lean"))
        assert "def NoFreeRide : Prop" in (lean/shared[-1]["path"]).read_text()
    else:
        item=report/"combined"
        project=json.loads((item/"project/inventory.json").read_text())
        run=json.loads((item/"report.json").read_text())
        image=item/"candidate.elf"
    assert sha256(image.read_bytes()).hexdigest()==run["elf_sha256"]
    assert set(run["generated"])==specs.keys()-set(run["manual"])
    assert project["missing"]==run["manual"] and project["complete"]==(not run["manual"])
    for tag,(impl,audit,names) in specs.items():
        handler=document("Percolator/Core/Impl/"+impl+".lean")
        promise=document("Percolator/Core/Audit/"+audit+".lean")
        assert all("("+d["path"]+")" in table[tag] for d in (promise,handler))
        text=(lean/promise["path"]).read_text()
        positions={}
        for name in names.split():
            hit,=re.finditer("^def "+re.escape(name)+r"\b",text,re.MULTILINE)
            positions[name]=1+text[:hit.start()].count("\n")
        entry=project["selectors"][str(tag)]
        assert review_rows[tag]["entry"]==entry["entry"]
        assert entry["generated"]==(tag in run["generated"])
        if entry["generated"]:
            assert handler["sha256"]==entry["handler_sha256"]
        if current:
            binding=run["bindings"][str(tag)]
            assert sha256((report/entry["output"]).read_bytes()).hexdigest()==entry["source_sha256"]==binding["source"]
            assert "IxOp."+review_rows[tag]["operation"]==entry["operation"]
            review_rows[tag].update(output=entry["output"],binding=binding)
        review_rows[tag].update(implementation=handler,promises=promise,review_locations=positions,
                                generated=entry["generated"])
    result=dict(scope=__doc__,rows=review_rows,shared=shared,candidate_sha256=run["elf_sha256"])
    if current:
        result.update(compiler=run["compiler"],reference=run["reference"],formal_equivalence=False)
    (report/"review-index.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Matched",len(specs),"dispatcher entries to their Lean review pages, definitions and implementation hashes.")
    print("History pages indexed separately. No certification inferred from coverage.")


if __name__=="__main__":
    assert __debug__ and sys.argv[3:] in ([],["--current"])
    review(Path(sys.argv[1]),Path(sys.argv[2]),current=bool(sys.argv[3:]))
