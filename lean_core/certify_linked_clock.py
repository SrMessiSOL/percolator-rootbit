"""Certify the exact field-range Core bundle from its entry point."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

PIN = "bd98a75ae0b75ef76ed8fdad876588b56b3e123e"
FIELD_SHA = "e813edca29272d99c02fe42fba936bb981dbe5f04ffe51908a4f18b64fd401d8"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("compiler",type=Path)
    p.add_argument("generated",type=Path)
    p.add_argument("output",type=Path)
    a = p.parse_args()
    compiler = a.compiler.resolve()
    assert subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip() == PIN
    os.environ["ROOTBIT_HOME"] = str(compiler)
    sys.path[:0] = [str(compiler),str(Path(__file__).resolve().parent)]
    import integrated as core
    from certify_clock_elf import make_promise
    from rb.checks.promises import certify_linked
    import rb
    assert compiler in Path(rb.__file__).resolve().parents
    source, promise = make_promise(a.generated,a.output)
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
    print("Full linked Core ELF",len(image),FIELD_SHA,"routes",len(routes),flush=True)
    try:
        _, report = certify_linked(promise,elf,selector=14,back_edge_limit=8)
    except (ValueError, TypeError, KeyError, IndexError) as exc:
        report = dict(status="inconclusive",reason=str(exc),elf_sha256=FIELD_SHA,selected_input_byte=14)
    result = dict(selector=14,compiler=PIN,core_selectors=len(core.SELECTORS),
                  linked_elf=report,scope="Fixed one-account exact one-byte loader ABI; successful clock; no CPI, precise errors or rollback.")
    (a.output/"selector14-linked.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2),flush=True)
    assert report["status"] == "proved" and report["claims"] == dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved"),report

if __name__ == "__main__":
    main()
