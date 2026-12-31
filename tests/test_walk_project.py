"""Require genuine generated bodies and exercise them in a complete application."""
from pathlib import Path
import sys
import json
from hashlib import sha256

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"tools"),str(ROOT/"lean_core")]
from port_project import collect
from port_link import build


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
    routes,opts=c.plan()
    opts["field_ranges"]=True
    image,report=build(data,sources,routes,opts,partial=True)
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
