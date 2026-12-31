"""Select one of two record exports without relaxing the refund rules."""
import json
from pathlib import Path
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PORT/"tools"))
from port_cli import lower
from port_records import record_target


def main(baseline,candidate,compiler,out):
    sys.path.insert(0,str(compiler.resolve()))
    from rb import ir
    base = PORT/"lean_core"
    project = json.loads((base/"port-project.json").read_text())
    module, = [m for m in project["modules"] if m["profile"]=="port-close-account-profile.json"]
    project["modules"]=[module]
    def settings(ref):
        return dict(handler=(ref/module["handler"]).read_text(),record_source=(ref/project["records"]).read_text(),
                    constants=(ref/project["constants"]).read_text(),dispatcher=(ref/project["dispatcher"]).read_text())
    cfg = json.loads((base/module["profile"]).read_text())
    control = lower(**settings(baseline),profile=cfg,linked_selector=19)
    cfg["entry"]="closePortfolio"
    assert lower(**settings(baseline),profile=cfg,linked_selector=19)==control
    assert cfg["fields"].pop("reserved")=="reserved"
    cfg["fields"]["bankrupt"]="bankrupt"
    args = settings(candidate)
    out.mkdir(parents=True,exist_ok=True)
    (out/module["profile"]).write_text(json.dumps(cfg,indent=2)+"\n")
    manifest=out/"project.json"
    manifest.write_text(json.dumps(project,indent=2)+"\n")
    target=out/"generated"
    subprocess.run([sys.executable,"-I",str(PORT/"tools"/"port_cli.py"),"project",str(manifest),
                    str(candidate),"--inventory","-o",str(target)],check=True)
    report=json.loads((target/"inventory.json").read_text())
    assert len(report["selectors"])==24 and not report["complete"]
    assert {k for k,v in report["selectors"].items() if v["generated"]}=={"19"}
    src=(target/module["output"]).read_text()
    assert src==control.replace("reserved:u32","bankrupt:u32")
    assert "close(portfolio, beneficiary, portfolio.trader)" in src and "account beneficiary signer mut" in src
    assert ir.encode_typed(src)[0]
    # Selecting the other entry must reach its real body, then refuse the
    # unsupported permissionless destination. No implicit authority fallback.
    other = dict(cfg,entry="closeEmptied",signer=False,roles={"pfl":"portfolio","taker":"beneficiary"})
    def select(profile):
        return record_target(args["handler"],args["dispatcher"],args["constants"],profile)
    raw,fn,code,tag=select(other)
    assert (fn,code,tag)==("closeEmptied",1,27)
    assert "Portfolio.q.bankrupt" in raw and "Portfolio.q.owner" not in raw
    def reject(profile=cfg,selector=19,**changes):
        try:
            lower(**{**args,**changes},profile=profile,linked_selector=selector)
        except ValueError:
            return
        raise AssertionError("unsupported record export accepted")
    reject(other,27)
    reject(selector=27)
    reject(dict(cfg,entry="unknown"))
    for key,old,new in [
        ("handler","p7 == 0","p7 == 1"),
        ("handler","⟨19, slot","⟨27, slot"),
        ("handler","signer := true","signer := false"),
        ("dispatcher","dsl_entry exactly closePortfolio ","dsl_entry exactly closeEmptied "),
    ]:
        changed=args[key].replace(old,new)
        assert changed!=args[key]
        reject(**{key:changed})
    print("Preserved owner-authorized closure at 19. Dispatch to 27 resolves but generation remains unsupported.")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
