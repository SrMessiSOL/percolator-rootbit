"""Independent CLI build, refusal and cross-program policy controls."""
from pathlib import Path
import sys
import json
import subprocess
from copy import deepcopy
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
from port_link import link_plan
from port_project import digest


def controls():
    # An unrelated router shares one source across two entry points.
    routes=[(31,"shared"),(45,"shared"),(52,"keep")]
    policy=dict(header_guards={"shared":1},trailing_inputs={"shared","keep"},
                errors={"global":3},handler_errors={"shared":{"local":5}})
    sources={"one":"new1","two":"new2"}
    rows={str(tag):dict(generated=True,output=n,source_sha256=digest(sources[n]))
          for tag,n in ((31,"one"),(45,"two"))}
    rows["52"]=dict(generated=False)
    data=dict(selectors=rows,missing=[52],complete=False)
    plan,flags=link_plan(data,sources,routes,policy,partial=True)
    assert plan==[(31,"new1"),(45,"new2"),(52,"keep")]
    assert flags["trailing_inputs"]=={"new1","new2","keep"}
    assert flags["header_guards"]=={"new1":1,"new2":1}
    assert flags["errors"]=={"global":3}
    assert flags["handler_errors"]=={"new1":{"local":5},"new2":{"local":5}}
    assert policy["trailing_inputs"]=={"shared","keep"}
    bad=deepcopy(data)
    bad["selectors"]["31"]["source_sha256"]=digest("keep")
    for a,b,c,partial in [(data,sources,routes,False),(dict(data,complete=True),sources,routes,True),
                          (data,dict(sources,one="altered"),routes,True),
                          (bad,dict(sources,one="keep"),routes,True),
                          (data,sources,routes[:-1],True),(data,sources,routes+routes[:1],True)]:
        try:
            link_plan(a,b,c,policy,partial=partial)
        except ValueError:
            continue
        raise AssertionError("invalid link plan accepted")
    print("Independent policy split and six strict refusal cases passed")


def main(lean,report):
    controls()
    out=report/"cli-build"
    cmd=[sys.executable,"-I",str(ROOT/"lean_core/build_port.py"),str(lean),"-o",str(out)]
    # Keep the original refusal check on the pre-offers inventory.
    inventory_cmd=[sys.executable,"-I",str(ROOT/"tools/port_cli.py"),"project",
                   str(ROOT/"lean_core/port-project.json"),str(lean),"-o",str(out)]
    for filename in ("port-payouts.json","port-tuple-candidate.json","port-walk.json"):
        inventory_cmd.extend(["--additional",filename])
    result=subprocess.run(inventory_cmd,capture_output=True,text=True)
    assert result.returncode==2 and "untranslated selectors: 11, 15, 23" in result.stderr and not out.exists(),result
    subprocess.run([*cmd,"--allow-partial"],check=True)
    info=json.loads((out/"build.json").read_text())
    previous=json.loads((report/"combined/report.json").read_text())
    assert not info["complete"] and not info["formal_equivalence"]
    assert (out/"partial.elf").read_bytes()==(report/"combined/candidate.elf").read_bytes()
    for k in ("manual","generated","elf_sha256"):
        assert info[k]==previous[k]
    assert sha256((out/"partial.elf").read_bytes()).hexdigest()==info["elf_sha256"]
    assert set(map(int,info["bindings"]))==set(info["generated"])
    for name in (out/"inventory.json",*out.glob("*.root")):
        assert name.read_bytes()==(report/"combined/project"/name.name).read_bytes()
    result=subprocess.run([*cmd,"--allow-partial"],capture_output=True,text=True)
    assert result.returncode==2 and sha256((out/"partial.elf").read_bytes()).hexdigest()==info["elf_sha256"]
    print("CLI historical image independently reproduced after refusing incomplete inventory",info["elf_sha256"])
    sys.path.insert(0,str(ROOT/"lean_core"))
    import integrated as c
    binary=(out/"partial.elf").read_bytes()
    peer=c.check.reference(ROOT/"lean_core/fixtures/core-521fd3c.elf")
    with (report/"cli-replay.txt").open("x") as stream:
        from contextlib import redirect_stdout
        with redirect_stdout(stream):
            c.check.run_sample([binary,peer],strict=True,limits=c.trading)
    print("CLI binary passed the full strict sample against Lean")
    c.replay_extended(binary,peer)
    c.summary("CLI settlement",c.settlement_cases.compare(binary,peer),57,40)
    c.summary("CLI variants",c.settlement_cases.compare_variants(binary,peer),384,227)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
