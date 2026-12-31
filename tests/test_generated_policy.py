"""Rebuild from generated exports alone and check the optional partial projection."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent/"lean_core")]
from generated_policy import plan, PLACEMENT
from toolchain import use_rootbit
use_rootbit()
from rb.dispatch import bundle
from rb.checks.check_bundle import check_bundle


def refused(data,sources,**kw):
    try:
        plan(data,sources,**kw)
    except ValueError:
        return
    raise AssertionError("unsupported bundle accepted")


def read(path):
    return (json.loads((path/"inventory.json").read_text()),
            {p.name:p.read_text() for p in path.glob("*.root")})


def main(project,candidate=None):
    data,sources=read(project)
    expected=(project/"program.elf").read_bytes()
    info=json.loads((project/"build.json").read_text())
    routes,flags=plan(data,sources)
    assert routes==plan(dict(data,selectors={int(k):v for k,v in data["selectors"].items()}),sources)[0]
    assert [t for t,_ in routes]==list(PLACEMENT)
    assert set(flags["dispatch_order"])==set(PLACEMENT)==set(info["generated"])
    assert info["complete"] is True and not info["manual"]
    assert "integrated" not in sys.modules
    image=bundle(routes,**flags)
    digest=sha256(image).hexdigest()
    assert digest==info["elf_sha256"] and image==expected,digest
    print("Generated-only bundle identical",len(image),digest,flush=True)
    invalid=deepcopy(data)
    invalid["selectors"]["11"]["linked_only"]=True
    refused(invalid,sources)
    refused(data,{**sources,"extra.root":"program unwanted"})
    name=data["selectors"]["15"]["output"]
    refused(data,{**sources,name:sources[name]+"\n"})
    refused(data,sources,projection=True)
    missing=deepcopy(data)
    missing.update(complete=False,missing=[27])
    missing["selectors"]["27"]=dict(operation="IxOp.closeEmptied",entry="ClosePortfolio.closeEmptiedEntry",generated=False)
    refused(missing,sources)
    assert plan(missing,sources,projection=True)==(routes,flags)
    assert missing["complete"] is False and missing["missing"]==[27]
    refused(dict(missing,complete=True),sources,projection=True)
    refused(dict(missing,missing=[]),sources,projection=True)
    if candidate:
        data,sources=read(candidate)
        refused(data,sources)
        before=deepcopy(data)
        routes,flags=plan(data,sources,projection=True)
        image=bundle(routes,**flags)
        checked=check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**flags)
        tags=sorted(t for row in checked["handlers"] for t in row["selectors"])
        digest=sha256(image).hexdigest()
        assert checked["elf_sha256"]==digest and tags==sorted(PLACEMENT)
        assert data==before and not data["complete"] and data["missing"]==[27]
        info=dict(complete=False,missing=[27],projected=tags,elf_sha256=digest,formal_equivalence=False)
        (candidate.parent/"projection.elf").write_bytes(image)
        (candidate.parent/"projection.json").write_text(json.dumps(info,indent=2)+"\n")
        print("Differential projection only",info,flush=True)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
