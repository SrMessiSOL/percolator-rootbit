"""Recheck independent contracts against the exact CLI build starting at PC 0.

Reuse the control's fixed ABI scopes. Do not inherit proofs across relinking
or infer any property of a route from the presence of a dispatch entry.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PIN="449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"
EXPECTED="e78d58c7c9b39e9f4fb93f0537ab13b8ee32b5ffb773439e492107ad55602005"


def main(compiler,report):
    compiler=compiler.resolve()
    assert subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()==PIN
    sys.path[:0]=[str(compiler),str(HERE)]
    from rb.checks.promises import certify_linked
    from resolution_invariant import conservation
    project=report/"cli-build"
    elf=project/"partial.elf"
    control=report/"combined/candidate.elf"
    meta=json.loads((project/"build.json").read_text())
    assert meta["elf_sha256"]==sha256(elf.read_bytes()).hexdigest()==EXPECTED
    assert elf.read_bytes()==control.read_bytes() and meta["compiler"]==PIN
    assert meta["manual"]==[10,11,12,15,23] and not meta["complete"]
    destination=report/"cli-certificates"
    destination.mkdir()
    specs={5:("portfolio",3,None),14:("clock",1,"start_wind_down.root"),
           16:("resolution",1,None),22:("key",3,"set_matcher.root")}
    for tag,(kind,count,source) in specs.items():
        folder=destination/str(tag)
        command=[sys.executable,"-I",str(HERE/("certify_linked_"+kind+".py")),str(compiler)]
        if source:
            command.append(str(project/source))
        command.append(str(folder))
        with (destination/(kind+"-control.log")).open("x") as log:
            subprocess.run(command,check=True,stdout=log)
        contracts=sorted(folder.glob("*.promise"))
        assert len(contracts)==count
        results=[]
        for promise in contracts:
            binary,out=certify_linked(promise,elf,selector=tag)
            assert binary==elf.read_bytes() and out["elf_sha256"]==EXPECTED
            assert out["selected_input_byte"]==tag and out["entry_pc"]==0 and out["status"]=="proved"
            assert out["claims"]==dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved")
            assert out["promise_sha256"]==sha256(promise.read_bytes()).hexdigest()
            results.append(out)
            if tag==16:
                original=json.loads((folder/"selector16.json").read_text())
                invariant=conservation(promise,out,original["results"]["standalone"])
                (folder/"cli-conservation.json").write_text(json.dumps(invariant,indent=2)+"\n")
        (folder/"cli-scopes.json").write_text(json.dumps(results,indent=2)+"\n")
        print("Proved linked CLI route",tag,count,"fixed ABI scopes",EXPECTED,flush=True)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
