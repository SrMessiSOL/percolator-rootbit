"""Exercise actual pinned elaborated Core; validate scopes and CPI order."""
from pathlib import Path
import json
import subprocess
import sys
from collections import Counter
from hashlib import sha256

SELECTORS={0,2,*range(4,18),19,*range(21,27)}
CORE_SHA="f85f48d1ddc824b6fa8a4f59643755887596b8aa8a4620b67ee6ff2822c22a40"
def check_steps(steps,available,ids,counts,calls):
    available=set(available)
    def ref(r):
        assert set(r["environment"]) <= available,r
    for row in steps:
        ident=row["id"]
        assert ident not in ids
        ids.add(ident)
        ref(row["expression"])
        kind=row["kind"]
        counts[kind]+=1
        if kind=="branch":
            ref(row["condition"]);ref(row["decision"])
            for arm in ("then","otherwise"):
                branch=row[arm]
                scope=check_steps(branch["steps"],available,ids,counts,calls)
                assert branch["result"] in scope
        elif kind=="pure-expression":
            ref(row["value"])
        else:
            assert row["semantics"]=="unresolved"
            for a in row["args"]:ref(a)
            if kind.startswith("cpi-"):
                calls.append(row["callee"])
        available.add(ident)
    return available

def exercise(folder, digest, selectors):
    source=folder/"core-kernel.json"
    assert sha256(source.read_bytes()).hexdigest()==digest
    cli=Path(__file__).resolve().parents[1]/"tools/port_cli.py"
    out=folder/"effect-plan.json"
    subprocess.run([sys.executable,"-I",str(cli),"kernel-effects",str(source),"-o",str(out)],check=True)
    plan=json.loads(out.read_text())
    assert plan["graph_sha256"]==digest and plan["executable_lowering"] is False
    assert {r["selector"] for r in plan["entries"]}==selectors
    counts=Counter()
    per_route={}
    for row in plan["entries"]:
        calls=[]
        scope=check_steps(row["steps"],{"input"},set(),counts,calls)
        assert row["result"] in scope and row["proof_omitted"] and not row["elf_certified"]
        per_route[row["selector"]]=calls
    check="LeanSVM.CPI.checkTokenProg"
    for tag in (6,8,24):
        assert per_route[tag]==[check,"LeanSVM.CPI.tokenTransferChecked"],per_route[tag]
    for tag in (7,9,21,25):
        assert per_route[tag]==[check,"LeanSVM.CPI.tokenTransferCheckedSigned"],per_route[tag]
    assert per_route[0]==[check,"LeanSVM.CPI.tokenInitializeAccount3"]
    assert not per_route[14] and not per_route[22]
    # A wrong instance cannot silently be treated as the trusted monad.
    graph=json.loads(source.read_text())
    for node in graph["nodes"]:
        if node.get("name")=="LeanSVM.SolanaM.instMonad":
            node["name"]="Invalid.monad"
    bad=folder/"bad-instance.json";bad.write_text(json.dumps(graph))
    rejected=folder/"invalid-plan.json"
    result=subprocess.run([sys.executable,"-I",str(cli),"kernel-effects",str(bad),"--selector","14","-o",str(rejected)],capture_output=True,text=True)
    assert result.returncode!=0 and not rejected.exists() and "noncanonical SolanaM instance" in result.stderr
    print("Actual SolanaM entries:",len(plan["entries"]),"plan nodes:",dict(counts))
    print("Eight CPI-bearing entries:",{k:v for k,v in per_route.items() if v})
    print("Branch scopes checked; foreign monad instance rejected. No Rootbit ELF emitted.")
    (folder/"effect-summary.json").write_text(json.dumps({"selectors":len(plan["entries"]),"nodes":dict(counts),"direct_cpi_calls":{k:v for k,v in per_route.items() if v},"executable_lowering":False},indent=2)+"\n")
if __name__=="__main__": exercise(Path(sys.argv[1]),CORE_SHA,SELECTORS)
