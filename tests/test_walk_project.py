"""Require genuine generated bodies and exercise them in a complete application."""
from pathlib import Path
import sys
import json
from hashlib import sha256

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"tools"),str(ROOT/"lean_core")]
from port_project import collect
from port_link import build


def controls(lean,sources):
    from port_walk_emit import generate
    core=lean/"Percolator/Core"
    inputs=[p.read_text() for p in (core/"Impl/PortfolioWalk.lean",core/"Compiled/Portfolio.lean",
            core/"Program.lean",core.parent/"Records.lean",core.parent/"Layout.lean",
            core/"Impl/Settle.lean",core/"Impl/Portfolio.lean")]
    profile=json.loads((ROOT/"lean_core/port-walk-profile.json").read_text())
    for i,before,after in [
            (0,"View.pair short Rec.Market.kLongOff","View.pair short Rec.Market.statusOff"),
            (0,".put Rec.Market.insFrontedOff w.lent",".put Rec.Market.insuranceOff w.lent"),
            (0,"setByte m.word0 4 status","setByte m.word0 9 status"),
            (0,"c ← close { q with","c ← ignored { q with"),
            (5,"checkedSub p.owed paid","unknownSub p.owed paid"),
            (6,"q.rest.openPositions 1","q.rest.missing 1")]:
        variant=inputs.copy()
        assert before in variant[i]
        variant[i]=variant[i].replace(before,after)
        try:
            generate(*variant,profile,"closeBroken")
        except ValueError:
            continue
        raise AssertionError(("unsupported callback accepted",before))
    variant=inputs.copy()
    variant[5]=variant[5].replace("2_000_000","3_000_000")
    for name in ("refresh","closeBroken"):
        _,alternate=generate(*variant,profile,name)
        assert "3000000" in alternate and alternate!=sources[name+".root"]
    print("Passed six Walk refusal controls and an alternate arithmetic constant",flush=True)


def main(lean,out):
    out.mkdir()
    extensions=["port-payouts.json","port-tuple-candidate.json","port-walk.json"]
    data,sources=collect(ROOT/"lean_core/port-project.json",lean,extensions)
    assert data["missing"]==[11,15,23] and not data["complete"]
    (out/"inventory.json").write_text(json.dumps(data,indent=2))
    import integrated as c
    for tag in (10,12):
        row=data["selectors"][tag]
        text=sources[row["output"]]
        assert text.count("in 0..len(books)")==2
        assert row["source_sha256"]==sha256(text.encode()).hexdigest()
        (out/row["output"]).write_text(text)
        print("Generated Walk",tag,len(text.splitlines()),row["source_sha256"],flush=True)
    controls(lean,sources)
    routes,opts=c.plan()
    opts["field_ranges"]=True
    image,report=build(data,sources,routes,opts,partial=True)
    assert report["elf_sha256"]=="75b707b2f642bcf606517263afee20149c0746a46d03d6180636df294624dada"
    assert len(report["generated"])==20 and report["manual"]==[11,15,23]
    (out/"partial.elf").write_bytes(image)
    (out/"build.json").write_text(json.dumps(report,indent=2))
    print("Linked Walks",len(image),report["elf_sha256"],flush=True)
    lean_elf=c.check.reference(ROOT/"lean_core/fixtures/core-521fd3c.elf")
    c.check.run_sample([image,lean_elf],strict=True,limits=c.trading)
    _,tags=c.economic_path(image,lean_elf,budget_checks=True)
    assert tags==c.SELECTORS
    print("Both walks passed the full strict sample and continuous history",flush=True)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
