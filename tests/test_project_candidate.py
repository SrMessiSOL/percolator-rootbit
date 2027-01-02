"""Inventory and type-check the cumulative 24-operation candidate project."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

PORT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(PORT/"lean_core"),str(PORT/"tools")]
from project_candidate import derive, reviewed_layout, CANDIDATE
from port_project import digest


def main(baseline,candidate,compiler,out):
    sys.path.insert(0,str(compiler.resolve()))
    from rb import ir
    manifest=derive(baseline,candidate,out/"profiles")
    old,new=[(root/"Percolator/Records.lean").read_text() for root in (baseline,candidate)]
    for key in ("bankrupt","vaultBump","liqFeeBps","entryK"):
        mutation=re.sub(r"(\|\s+)"+key+r"\b",r"\1replacement",new)
        assert mutation!=new,key
        try:
            reviewed_layout(old,mutation)
        except ValueError:
            continue
        raise AssertionError(("accepted changed schema",key))
    cmd=[sys.executable,"-I",str(PORT/"tools"/"port_cli.py"),"project",str(manifest),str(candidate)]
    dest=out/"generated"
    subprocess.run([*cmd,"--inventory","-o",str(dest)],check=True)
    report=json.loads((dest/"inventory.json").read_text())
    assert not report["complete"] and report["missing"]==[27]
    assert len(report["selectors"])==24 and report["selectors"]["27"]["generated"] is False
    strict=out/"strict"
    refused=subprocess.run([*cmd,"-o",str(strict)],text=True,capture_output=True)
    assert refused.returncode==2 and "untranslated selectors: 27" in refused.stderr and not strict.exists()
    typed={}
    for key,row in report["selectors"].items():
        if not row["generated"]:
            continue
        src=(dest/row["output"]).read_text()
        assert digest(src)==row["source_sha256"]
        print("Typing",key,row["operation"],flush=True)
        blob=ir.encode_typed(src,compact_predicates=True,signed_word=True)[0]
        assert blob
        typed[key]=sha256(blob).hexdigest()
    assert len(typed)==23
    result=dict(reference=CANDIDATE,ir_sha256=typed,missing=[27],linked=False,formal_equivalence=False)
    (out/"typed.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Candidate typed selectors",sorted(map(int,typed)),"missing",report["missing"])


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
