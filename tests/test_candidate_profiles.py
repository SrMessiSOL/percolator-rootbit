"""Screen generic, opt-in compiler options without replacing the reviewed image.

Each successful build must pass the normal Port CLI link checks and replay on
the same signed messages as both the exact baseline ELF and independent Lean
reference. Candidate bytes have no inherited machine certificates. An option
refused by the emitter is recorded, never retried with weaker checks.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(HERE/"tests"), str(HERE/"lean_core"), str(HERE/"tools")]
from test_candidate_replay import LEAN, core
from build_port import BASE, CANDIDATE, CURRENT_COMPILER
from certify_dispatch import scan_lemma, verify as verify_dispatch
from generated_policy import plan
from port_link import build, link_plan
from rb import build_profile
from rb.dispatch import bundle


def variants():
    # Use only public compiler options. The ABI, layouts, permissions, CPI
    # destinations, error priorities and source code are identical throughout.
    calls = dict(build_profile.CALLS)
    dispatch = dict(build_profile.DISPATCH)
    ratios = dict(compact_ratios=True, path_bounds=True, bounded_ratios=True)
    yield "cpi", calls
    yield "ratios", ratios
    yield "dispatch", dispatch
    yield "dispatch-ratios", {**dispatch, **ratios}
    # Shared local calls and private spills are mutually exclusive.
    yield "outline", dict(private_spills=False, outline=True, repeats=True,
                          match_by_content=True, nested=True)


def history(image, lean, baseline, tags):
    costs = []
    rows, covered = core.economic_path(image, lean, baseline=baseline, costs=costs,
                                       budget_checks=True, public_exit=True)
    assert len(rows)==len(costs)==87 and covered==set(tags)
    assert sum(failed for _,failed,*_ in costs)==5
    assert [(name,r,l) for name,_,_,r,l,_ in costs]==rows
    assert all(size<=1232 and base is not None for _,_,size,_,_,base in costs)
    return [dict(index=i,name=name,rollback=failed,wire_bytes=size,cu=r,
                 baseline_cu=base,lean_cu=l,delta=r-base)
            for i,(name,failed,size,r,l,base) in enumerate(costs,1)]


def measure(name, image, lean, baseline, tags):
    rows = history(image, lean, baseline, tags)
    summary = dict(elf_bytes=len(image), elf_sha256=sha256(image).hexdigest(),
                   cu=sum(t["cu"] for t in rows), lean_cu=sum(t["lean_cu"] for t in rows),
                   baseline_cu=sum(t["baseline_cu"] for t in rows),
                   commit_cu=sum(t["cu"] for t in rows if not t["rollback"]),
                   rollback_cu=sum(t["cu"] for t in rows if t["rollback"]),
                   cheaper=sum(t["delta"]<0 for t in rows),
                   costlier=sum(t["delta"]>0 for t in rows),
                   worst_increase=max(0,max(t["delta"] for t in rows)))
    print("Profile",name,json.dumps(summary),flush=True)
    return dict(status="replayed",summary=summary,transactions=rows)


def main(folder, reference):
    if not __debug__:
        raise RuntimeError("assertions required")
    compiler = Path(os.environ["ROOTBIT_HOME"]).resolve()
    assert compiler in Path(build_profile.__file__).resolve().parents
    assert subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],
                                   text=True).strip()==CURRENT_COMPILER
    meta = json.loads((folder/"build.json").read_text())
    inventory = json.loads((folder/"inventory.json").read_text())
    sources = {p.name:p.read_bytes().decode("utf8") for p in folder.glob("*.root")}
    tags = sorted(core.SELECTORS|{27})
    assert len(tags)==24 and meta["generated"]==tags and meta["manual"]==[]
    assert meta["compiler"]==CURRENT_COMPILER and meta["profile_base"]==BASE
    assert meta["reference"]==CANDIDATE and meta["complete"] and not meta["formal_equivalence"]
    baseline,lean = (folder/"program.elf").read_bytes(),reference.read_bytes()
    assert len(lean)==260200 and sha256(lean).hexdigest()==LEAN
    assert len(baseline)==meta["size"] and sha256(baseline).hexdigest()==meta["elf_sha256"]
    routes,options = plan(inventory,sources)
    rebuilt,review = build(inventory,sources,routes,options)
    assert rebuilt==baseline and {str(k):v for k,v in review["bindings"].items()}==meta["bindings"]
    scan_lemma()
    verify_dispatch(list(struct.iter_unpack("<BBhi",baseline[120:])),tags)
    control = measure("baseline",baseline,lean,baseline,tags)
    assert all(t["delta"]==0 for t in control["transactions"])
    results = {}
    output = folder/"profile-screen"
    output.mkdir()
    report = dict(compiler=CURRENT_COMPILER,reference=CANDIDATE,reference_sha256=LEAN,
                  selectors=tags,baseline=control,variants=results,default_changed=False,
                  machine_certificates_transferred=False,formal_equivalence=False)
    for name,overlay in variants():
        print("Trying",name,json.dumps(overlay,sort_keys=True),flush=True)
        flags = {**options,**overlay}
        bound,policy = link_plan(inventory,sources,routes,flags)
        assert bound==routes
        try:
            # Distinguish a refused optimization from an accepted executable
            # failing verification. The latter must fail this workflow.
            emitted = bundle(bound,**policy)
        except ValueError as error:
            results[name] = dict(status="compiler_refused",reason=str(error),options=overlay)
            print("Compiler refused",name,str(error),flush=True)
        else:
            # build() repeats emission, checks the exact image with reads,
            # fixed regions and direct fields, then verifies typed IR hashes.
            image,record = build(inventory,sources,routes,flags)
            assert emitted==image and record["complete"] and record["manual"]==[]
            assert record["generated"]==tags and set(record["bindings"])==set(tags)
            assert all(b["source"]==meta["bindings"][str(tag)]["source"]
                       for tag,b in record["bindings"].items())
            verify_dispatch(list(struct.iter_unpack("<BBhi",image[120:])),tags)
            trial = measure(name,image,lean,baseline,tags)
            for row,base in zip(trial["transactions"],control["transactions"],strict=True):
                for key in ("index","name","rollback","wire_bytes","baseline_cu","lean_cu"):
                    assert row[key]==base[key], (name,key,row,base)
            assert trial["summary"]["elf_sha256"]==record["elf_sha256"]
            results[name] = dict(**trial,options=overlay,bindings=record["bindings"])
            (output/(name+".elf")).write_bytes(image)
        (output/"results.json").write_text(json.dumps(report,indent=2)+"\n")
    assert any(r["status"]=="replayed" for r in results.values()),"all profiles refused"
    assert baseline==(folder/"program.elf").read_bytes()


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
