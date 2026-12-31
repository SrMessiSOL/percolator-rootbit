"""Compile one isolated positioned look per OfferCall and check its input projections."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"tools"),str(ROOT/"tests")]
from toolchain import use_rootbit
use_rootbit()
from rb import ir
from port_offer_views import generate
from port_offer_scalar import lower


def main(lean,report):
    impl=lean/"Percolator/Core/Impl"
    shared=impl/"TradeRecords.lean"
    dispatcher=impl.parent/"Program.lean"
    schema=impl.parent.parent/"Records.lean"
    constants=impl.parent.parent/"Layout.lean"
    support=[impl/(n+".lean") for n in ("TradeFill","Settle","Portfolio")]
    deps=[p.read_text() for p in (dispatcher,schema,constants)]
    deps.extend([[p.read_text() for p in support],lower])
    lib=shared.read_text()
    rows={}
    for name,tag,ports in (("Trade",11,[1,2]),("TakeoverProgram",15,[2,1]),("TradeWithMatcher",23,[1,3])):
        handler=impl/(name+".lean")
        src=handler.read_text()
        row=generate(src,lib,*deps)
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"view.json"
            args=[sys.executable,"-I",ROOT/"tools/port_offer_views.py",handler,"--shared",shared,
                  "--dispatcher",dispatcher,"--records",schema,"--constants",constants,"-o",path]
            for p in support:
                args.extend(["--support",p])
            subprocess.run(args,check=True)
            exported=json.loads(path.read_text())
        assert exported.pop("inputs")==[dict(module=p.name,sha256=sha256(p.read_bytes()).hexdigest())
                                          for p in [handler,shared,dispatcher,schema,constants,*support]]
        assert exported==row
        assert row["selector"]==tag and row["table_indices"]==ports
        assert not row["generated"] and not row["formal_equivalence"]
        assert row["callbacks"]==["TradeRecords.positionOf"]*2+[name+".lookCalc"]
        assert list(row["updates"])==(["gains","other","flags"] if tag==15 else ["counts","credT","credM"])
        assert row["wire_reads"]==[dict(field="value" if tag==15 else "qty",offset=0 if tag==15 else 2,binding="arg0")]
        expected=[("party0",None,104),("party1",None,104)]
        expected.extend(("context",None,v) for v in
                        [304,320,336,312,328,344,8,360,368,376,384,280,208,216,256,0,288,264])
        expected.extend(("party"+str(i),"row"+str(i),offset) for i in range(2)
                        for offset in [0,48,56,64,72,80,88])
        assert [(x["role"],x["base"],x["offset"]) for x in row["view_loads"]]==expected
        assert all(x["bits"]==64 for x in row["view_loads"])
        (report/f"offer-look-{tag}.root").write_text(row["harness"])
        encoded=ir.encode_typed(row["harness"])[0]
        row["ir_sha256"]=sha256(encoded).hexdigest()
        alternative=lib.replace("← View.u64 Rec.Leg.cachedMmOff","← View.u64 Rec.Leg.cachedImOff")
        changed=generate(src,alternative,*deps)
        assert changed["fragment"]!=row["fragment"] and ir.encode_typed(changed["harness"])[0]!=encoded
        for a,b in [
                (src.replace("row := marketAsk","row := missing"),lib),
                (re.sub(r"(← lookCalc [^\n]*) m p q",r"\1 m q p",src),lib),
                (src,lib.replace("def position : View 96 Position","def position : View 95 Position")),
                (src,lib.replace("Rec.Leg.cachedMmOff","Rec.Leg.unknownOff")),
                (src,lib.replace("View (Rec.Market.size.toNat) MarketAsk","View (Rec.Market.size.toNat) Position"))]:
            assert (a,b)!=(src,lib)
            try:
                generate(a,b,*deps)
            except ValueError:
                continue
            raise AssertionError("unsupported view change accepted")
        row.pop("harness")
        rows[tag]=row
        print("Partial OfferCall",tag,"one positioned callback",row["ir_sha256"])
    (report/"offer-look.json").write_text(json.dumps(rows,indent=2)+"\n")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
