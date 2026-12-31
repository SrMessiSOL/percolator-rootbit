"""Regenerate the original control and screen generic compiler options.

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
from port_link import build, register_options
from rb import build_profile


def variants():
    # Use only public compiler options. The ABI, layouts, permissions, CPI
    # destinations, error priorities and source code are identical throughout.
    calls = dict(build_profile.CALLS)
    dispatch = dict(build_profile.DISPATCH)
    ratios = dict(compact_ratios=True, path_bounds=True, bounded_ratios=True)
    common = {**calls, **ratios}
    words = dict(**common, word_quotients=True, scalar_cleanup=True, compact_words=True)
    yield "combined", common
    yield "words", words
    yield "width", dict(**words, shared_width=True, reuse_arity=True)
    yield "registers", dict(**words, frame_registers=True)
    yield "quotients", dict(**common, word_quotients=True)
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
    selected,lean = (folder/"program.elf").read_bytes(),reference.read_bytes()
    assert len(lean)==260200 and sha256(lean).hexdigest()==LEAN
    assert len(selected)==meta["size"] and sha256(selected).hexdigest()==meta["elf_sha256"]
    assert meta["optimization"]==register_options()
    routes,options = plan(inventory,sources)
    baseline,review = build(inventory,sources,routes,options)
    assert sha256(baseline).hexdigest()=="6ee612a039bb204731844fb82b59a3b64ea6d219e169282a37322cc59c5f57ad"
    assert len(baseline)==581920 and review["generated"]==tags and not review["manual"]
    scan_lemma()
    verify_dispatch(list(struct.iter_unpack("<BBhi",baseline[120:])),tags)
    control = measure("baseline",baseline,lean,baseline,tags)
    assert all(t["delta"]==0 for t in control["transactions"])
    results = {}
    output = folder/"profile-screen"
    output.mkdir()
    report = dict(compiler=CURRENT_COMPILER,reference=CANDIDATE,reference_sha256=LEAN,
                  selectors=tags,baseline=control,variants=results,selected="registers",
                  machine_certificates_transferred=False,formal_equivalence=False)
    for name,overlay in variants():
        print("Trying",name,json.dumps(overlay,sort_keys=True),flush=True)
        flags = {**options,**overlay}
        try:
            # One strict link. Only the compiler and its independent checker
            # can refuse a probe. No rejected executable is written or run.
            image,record = build(inventory,sources,routes,flags)
        except ValueError as error:
            tb = error.__traceback__
            while tb.tb_next:
                tb = tb.tb_next
            origin = Path(tb.tb_frame.f_code.co_filename).resolve()
            if name not in ("dispatch","dispatch-ratios","outline") or compiler/"rb" not in origin.parents:
                raise
            stage = "checker_refused" if compiler/"rb"/"checks" in origin.parents else "compiler_refused"
            results[name] = dict(status=stage,reason=str(error),options=overlay,
                                 origin=str(origin.relative_to(compiler)),eligible=False)
            print("Rejected profile",name,stage,str(error),flush=True)
        else:
            assert record["complete"] and record["manual"]==[]
            assert record["generated"]==tags and set(record["bindings"])==set(tags)
            assert all(b["source"]==meta["bindings"][str(tag)]["source"]
                       for tag,b in record["bindings"].items())
            verify_dispatch(list(struct.iter_unpack("<BBhi",image[120:])),tags)
            trial = measure(name,image,lean,baseline,tags)
            for row,base in zip(trial["transactions"],control["transactions"],strict=True):
                for key in ("index","name","rollback","wire_bytes","baseline_cu","lean_cu"):
                    assert row[key]==base[key], (name,key,row,base)
            assert trial["summary"]["elf_sha256"]==record["elf_sha256"]
            if name=="registers":
                assert overlay==register_options() and image==selected
                assert {str(k):v for k,v in record["bindings"].items()}==meta["bindings"]
                measured=json.loads((folder/"history-costs.json").read_text())
                assert measured["elf_sha256"]==record["elf_sha256"]
                for a,b in zip(trial["transactions"],measured["transactions"],strict=True):
                    assert a["name"]==b["name"] and a["cu"]==b["rootbit_cu"] and a["lean_cu"]==b["lean_cu"]
            results[name] = dict(**trial,options=overlay,bindings=record["bindings"])
            (output/(name+".elf")).write_bytes(image)
        (output/"results.json").write_text(json.dumps(report,indent=2)+"\n")
    for name in ("cpi","ratios","combined","registers"):
        trial=results[name]["summary"]
        assert trial["elf_bytes"]<len(baseline) and trial["costlier"]==0 and trial["cheaper"]>0
    assert selected==(folder/"program.elf").read_bytes()


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
