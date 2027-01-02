"""Certify the exact field-range Core bundle from its entry point."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

PIN = "449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"
FIELD_SHA = "b0a2a978613db30b797d1fd90cf6cb1a4da6151d292ea614309def9cf2752af2"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("compiler",type=Path)
    p.add_argument("generated",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--project",type=Path,help="complete build_port.py output from the unified compiler")
    a = p.parse_args()
    compiler = a.compiler.resolve()
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from linked_project import check_revision,load_project,write_scopes,provenance
    revision=check_revision(compiler,a.project,PIN)
    if a.project is not None:
        assert a.generated.resolve(strict=True)==(a.project/"start_wind_down.root").resolve(strict=True)
    os.environ["ROOTBIT_HOME"] = str(compiler)
    sys.path[:0] = [str(compiler),str(Path(__file__).resolve().parent)]
    import integrated as core
    from certify_clock_elf import make_promise
    from rb.checks.promises import certify_linked
    import rb
    assert compiler in Path(rb.__file__).resolve().parents
    source, promise = make_promise(a.generated,a.output)
    if a.project is not None:
        image,digest=load_project(core,compiler,a.project,14,source.decode("utf8"))
    else:
        digest=FIELD_SHA
        routes,options = core.plan()
        assert {tag for tag,_ in routes} == core.SELECTORS
        assert [s for tag,s in routes if tag == 14] == [source.decode("utf8")]
        options["field_ranges"] = True
        image = core.check.bundle(routes,**options)
        assert sha256(image).hexdigest() == FIELD_SHA
        checked = core.check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
        assert checked["elf_sha256"] == FIELD_SHA
        core.inventory(checked["handlers"])
    elf = a.output/"full-core.elf"
    elf.write_bytes(image)
    build=provenance(a.project,revision)
    if a.project is None:
        build["core_selectors"]=len(core.SELECTORS)
    print("Full linked Core ELF",len(image),digest,"routes",build["core_selectors"],flush=True)
    try:
        _, report = certify_linked(promise,elf,selector=14,back_edge_limit=8)
    except (ValueError, TypeError, KeyError, IndexError) as exc:
        report = dict(status="inconclusive",reason=str(exc),elf_sha256=digest,selected_input_byte=14)
    result = dict(selector=14,**build,
                  linked_elf=report,scope="Fixed one-account exact one-byte loader ABI; successful clock; no CPI, precise errors or rollback.")
    (a.output/"selector14-linked.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2),flush=True)
    assert report["status"] == "proved" and report["claims"] == dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved"),report
    if a.project is not None:
        write_scopes(a.output,14,digest,[report])


if __name__ == "__main__":
    main()
