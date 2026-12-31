"""Validate fresh checked Core exports and their typed SolanaM/CPI plans.

The historical CLI entry points still require their original 23-row graph
and compiler pins. This path requires an independently built 24-row DAG.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent/"tools"
sys.path[:0] = [str(HERE), str(TOOLS), str(TOOLS/"lean_export")]
from validate import check_graph
from port_project import rows
import test_kernel_effects as effects
import test_kernel_cpi as cpi
import test_kernel_values as values

LEAN = "abe5eed176d2a18e48cf4c430c3c76d571fc74ee"
SVM = "8393f43f591e5caf7a0b4e68725d0d231bc7bc44"
COMPILER = "8b78fb60996ab2a9350a9756d59343a11396237d"
TAGS = effects.SELECTORS | {27}
SPL = {0,6,7,8,9,21,24,25}
NEW = "Percolator.Core.Impl.ClosePortfolio.closeEmptiedEntry"


def revision(path):
    return subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()


def hashes(folder):
    return {f:sha256((folder/f).read_bytes()).hexdigest()
            for stem in ("fixture-kernel.json", "core-kernel.json")
            for f in (stem, stem+".constructors.json")}


def export(folder, upstream):
    assert revision(upstream)==LEAN and revision(upstream/".lake/packages/lean-svm")==SVM
    subprocess.run(["git","-C",str(upstream),"diff","--exit-code","HEAD","--","Percolator"],check=True)
    table = rows((upstream/"Percolator/Core/Program.lean").read_text(),
                 (upstream/"Percolator/Layout.lean").read_text())
    assert set(table)==TAGS and table[27]["operation"]=="IxOp.closeEmptied"
    fixture = check_graph(folder/"fixture-kernel.json",{7,19})
    core = check_graph(folder/"core-kernel.json", TAGS)
    assert core["dispatcher"]=="Percolator.Core.rows" and core["sha256"]!=effects.CORE_SHA
    assert len(core["rows"])==24 and len({r["entry"] for r in core["rows"]})==24
    for row in core["rows"]:
        name = table[row["selector"]]["entry"]
        assert row["entry"] in ("Percolator.Core."+name,"Percolator.Core.Impl."+name), row
        assert row["normalized_anchors"]>0, row
    assert next(r for r in core["rows"] if r["selector"]==27)["entry"]==NEW
    files = hashes(folder)
    assert files["fixture-kernel.json"]=="9c70397fe471cc809232e5fc1a519dfbc31107006e308430a7fdc1380000bf2f"
    assert files["fixture-kernel.json.constructors.json"]=="7efa1032bcb2be3ea7cd23c04da34abb1eaa31df6aa5931f094573a2fec4479b"
    for name, graph in (("fixture",fixture),("core",core)):
        side = json.loads((folder/f"{name}-kernel.json.constructors.json").read_text())
        assert side["schema"]==1 and side["dispatcher"]==graph["dispatcher"] and side["constructors"]
        for item in side["constructors"]:
            assert 0<=item["type"]<graph["node_count"]
    report = dict(reference=LEAN,lean_svm=SVM,compiler=COMPILER,hashes=files,core=core,fixture=fixture,
                  executable_lowering=False,elf_certified=False)
    (folder/"kernel-inventory.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Fresh 24-selector Core kernel export",core["sha256"],core["node_count"],"nodes")
    print("All selector and entry pairs agree with the pinned source dispatcher.")


def validate_plan(folder, filename, digest):
    plan = json.loads((folder/filename).read_text())
    assert plan["graph_sha256"]==digest and not plan["executable_lowering"] and not plan["cpi_certified"]
    by_tag = {e["selector"]:e for e in plan["entries"]}
    assert len(plan["entries"])==len(by_tag)==24 and by_tag.keys()==TAGS
    assert {k for k,e in by_tag.items() if e["cpi_contracts"]}==SPL
    assert by_tag[27]["entry"]==NEW and by_tag[27]["wrapper"]["kind"]=="checked-exactly"
    assert all(e["proof_omitted"] and not e["rootbit_emitted"] and not e["elf_certified"]
               for e in by_tag.values())
    return by_tag


def main(stage,folder,repo):
    if not __debug__:
        raise RuntimeError("assertions required")
    if stage=="export":
        return export(folder,repo)
    report = json.loads((folder/"kernel-inventory.json").read_text())
    assert report["reference"]==LEAN and report["lean_svm"]==SVM
    assert revision(repo)==report["compiler"]==COMPILER and hashes(folder)==report["hashes"]
    digest = report["hashes"]["core-kernel.json"]
    if stage=="effects":
        effects.exercise(folder,digest,TAGS)
        validate_plan(folder,"effect-plan.json",digest)
    elif stage=="cpi":
        validate_plan(folder,"effect-plan.json",digest)
        cpi.exercise(folder,repo,COMPILER)
    elif stage=="values":
        values.fixture_cpi(repo,COMPILER)
        values.exercise(folder,repo,COMPILER,len(TAGS))
        validate_plan(folder,"scalar-origin-plan.json",digest)
    else:
        raise ValueError("unknown check")
    print("Candidate",stage,"checks completed. CPI fixtures exercise isolated fragments.")


if __name__=="__main__":
    main(sys.argv[1],Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve())
