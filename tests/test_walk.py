"""PassedWalk fragments must agree with both programs, without claiming callback coverage."""
from pathlib import Path
import sys
import json
import re

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"tools"))
from port_walk import extract


def main(ref):
    core = ref/"Percolator/Core"
    inputs = [p.read_text() for p in [
        core/"Impl/PortfolioWalk.lean", core/"Compiled/Portfolio.lean", core/"Program.lean",
        core.parent/"Records.lean", core.parent/"Layout.lean", core/"Impl/Settle.lean"]]
    config = json.loads((ROOT/"lean_core/port-walk-profile.json").read_text())
    result = extract(*inputs, config)
    assert not result["complete"] and set(result["selectors"])=={10,12}
    for tag, filename, step in [(10,"refresh","pay"),(12,"liquidate","payOrClose")]:
        item = result["selectors"][tag]
        assert not item["generated"] and step in item["unresolved_callbacks"]
        assert item["array"]==dict(first=136,stride=96,used=0,id=8,key=16,count=8)
        assert item["state"]==["free","debt","spare","slot"]
        text = (ROOT/"lean_core"/(filename+".root")).read_text()
        cursor = 0
        for label, lines in item["blocks"].items():
            fragment = "\n".join(lines)+"\n"
            assert text.count(fragment) == 1, (tag,label,fragment)
            cursor = text.index(fragment,cursor)+len(fragment)
        print("Partial Walk",tag,"verified",len(item["blocks"]),"blocks, unresolved",item["unresolved_callbacks"])
    for idx,old,new in [
        (0,"acc := 1, first","acc := 0, first"),
        (0,"View.u8 Rec.Leg.sideOff","View.u64 Rec.Leg.sideOff"),
        (0,".put Rec.Leg.cachedImOff w.im",".put Rec.Leg.cachedMmOff w.im"),
        (0,"used := Rec.Leg.activeOff","used := Rec.Leg.rawBasisOff"),
        (0,"key := Rec.Leg.marketOff","key := Rec.Leg.entryKOff"),
        (0,"s.a < s.b","s.a ≤ s.b"),
        (0,"totalImOff im .nil","totalImOff mm .nil"),
        (0,"payOrClose fun w","unknown fun w"),
        (0,"Rec.Market.account { writable := true }","Rec.Market.account { writable := false }"),
        (1,"svm_passed_walk refresh","svm_passed_walk unused"),
        (2,"PortfolioProgram.closeBroken.entry","PortfolioProgram.refresh.entry"),
        (3,"Leg.size * MAX_LEGS","Leg.size * 10"),
        (5,"0xFFFFFFFFFFFFFFFF","0xFF"),
    ]:
        changed = inputs.copy()
        changed[idx] = changed[idx].replace(old,new)
        assert changed != inputs
        try:
            extract(*changed,config)
        except ValueError:
            continue
        raise AssertionError((idx,old))
    changed = inputs.copy()
    changed[4] = re.sub(r"(def MAX_LEGS\s*: UInt64 := )8\b",r"\g<1>6",inputs[4])
    changed[4] = re.sub(r"(def liquidate\s*: UInt8 := )12\b",r"\g<1>49",changed[4])
    changed[0] = changed[0].replace("errOrder := PErr.marketMismatch","errOrder := PErr.dexMismatch")
    alt = extract(*changed,config)["selectors"][49]
    assert alt["array"]["count"]==6
    assert "require data_len(portfolio) == 712 else 32" in alt["blocks"]["accounts_and_count"]
    assert "    require market.mid > previous else 127" in alt["blocks"]["lookup"]
    assert "for x in 0..6" in alt["blocks"]["reduce"]
    print("Walk rejection controls and alternate shape passed")


if __name__=="__main__":
    main(Path(sys.argv[1]))
