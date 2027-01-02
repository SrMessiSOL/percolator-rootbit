"""End-to-end partial lowering. Re-link the generated sources into the actual Core ELF."""
from hashlib import sha256
from pathlib import Path
import json
import sys
import subprocess

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"tools"),str(ROOT/"lean_core")]
import integrated
from certify_linked_clock import FIELD_SHA
from rb import ir
from port_project import rows
from selector_evidence import selector_rows


def replace_sources(obj, mapping):
    # Dispatch options include per-source error and account policies.
    if isinstance(obj, str):
        return mapping.get(obj, obj)
    if isinstance(obj, dict):
        return {replace_sources(k,mapping):replace_sources(v,mapping) for k,v in obj.items()}
    if isinstance(obj,(set,list,tuple,frozenset)):
        return type(obj)(replace_sources(v,mapping) for v in obj)
    return obj


def main(reference, report):
    dest = report/"project"
    cmd = [sys.executable, "-I", str(ROOT/"tools/port_cli.py"), "project",
           str(ROOT/"lean_core/port-project.json"), str(reference), "-o", str(dest)]
    failure = subprocess.run(cmd,text=True,capture_output=True)
    assert failure.returncode == 2 and "untranslated selectors:" in failure.stderr, failure
    assert not dest.exists()
    subprocess.run([*cmd, "--inventory"],check=True)
    result = json.loads((dest/"inventory.json").read_text())
    by_tag = {int(tag):v for tag,v in result["selectors"].items()}
    expected = selector_rows(reference)
    assert set(by_tag) == set(expected) == integrated.SELECTORS
    for t, entry in by_tag.items():
        assert entry["entry"] == expected[t]["entry"]
        assert entry["operation"] == "IxOp."+expected[t]["operation"]
    done = {t for t,x in by_tag.items() if x["generated"]}
    assert done == {0,2,5,6,8,13,14,16,17,19,22,24,26}, done
    assert result["missing"] == sorted(set(expected)-done) and not result["complete"]
    assert {t for t in done if by_tag[t]["linked_only"]} == {19,26}
    routes, options = integrated.plan()
    mapping = {}
    for t in sorted(done):
        item = by_tag[t]
        raw = (dest/item["output"]).read_bytes()
        assert sha256(raw).hexdigest() == item["source_sha256"]
        original, = [s for k,s in routes if k == t]
        assert ir.encode_typed(original)[0] == ir.encode_typed(raw.decode())[0]
        mapping[original] = raw.decode()
    assert {k for k,s in routes if s in mapping} == done
    routes = replace_sources(routes, mapping)
    options = replace_sources(options, mapping)
    options["field_ranges"] = True
    image = integrated.check.bundle(routes, **options)
    assert sha256(image).hexdigest() == FIELD_SHA
    assert image == (report/"field-core.elf").read_bytes()
    print("Re-linked generated handlers",sorted(done),"same unified ELF",FIELD_SHA)
    # Reject duplicate and out-of-range entries without relying on the benchmark layout.
    for entries in ["(1, One.x), (1, Other.y)", "(256, Item.go)", "(9, X.f), invalid"]:
        try:
            rows("def rows : OpcodeRows := ["+entries+"]\ndef program x := x","")
        except ValueError:
            continue
        raise AssertionError("invalid source dispatcher accepted")


if __name__ == "__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
