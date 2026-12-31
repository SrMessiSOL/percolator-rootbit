"""Check source and typed IR for collateral transfers on both Lean revisions.

The candidate port is intentionally an incomplete project. No candidate ELF
or whole-program equivalence is inferred from these two source updates.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PORT/"tools"))
from port_cli import lower
from port_credit import field_update, header_reset
from port_project import digest


def rejected(fn,*args,**kw):
    try:
        fn(*args,**kw)
    except ValueError:
        return
    raise AssertionError("accepted an unsupported write")


def main(baseline,candidate,compiler,out):
    sys.path.insert(0,str(compiler.resolve()))
    from rb import ir
    base = PORT/"lean_core"
    project = json.loads((base/"port-project.json").read_text())
    payouts = json.loads((base/"port-payouts.json").read_text())
    modules = project["modules"]+payouts["modules"]
    outputs = {6:"deposit_collateral.root",7:"lookup.root",8:"deposit_pot.root"}
    project["modules"] = [m for m in modules if m["output"] in outputs.values()]
    assert len(project["modules"])==3
    summary = {}
    previous = {}
    for key,ref,is_new in (("baseline",baseline,False),("candidate",candidate,True)):
        target = out/key
        target.mkdir(parents=True,exist_ok=True)
        manifest = target/"project.json"
        manifest.write_text(json.dumps(project,indent=2)+"\n")
        profiles = {}
        for item in project["modules"]:
            name = item["profile"]
            cfg = json.loads((base/name).read_text())
            if is_new and item["output"]!=outputs[8]:
                abi = cfg["layout"]["pfl"] if cfg["family"]=="lookup-debit" else cfg
                assert abi["fields"].pop("reserved")=="reserved"
                abi["fields"]["bankrupt"]="bankrupt"
            (target/name).write_text(json.dumps(cfg,indent=2)+"\n")
            profiles[item["output"]]=cfg
        dest = target/"generated"
        subprocess.run([sys.executable,"-I",str(PORT/"tools"/"port_cli.py"),"project",str(manifest),
                        str(ref),"--inventory","-o",str(dest)],check=True)
        report = json.loads((dest/"inventory.json").read_text())
        assert not report["complete"] and len(report["selectors"])==23+int(is_new)
        assert {int(k) for k,v in report["selectors"].items() if v["generated"]}=={6,7,8,24}
        summary[key]={}
        for tag,name in outputs.items():
            source = (dest/name).read_text()
            assert digest(source)==report["selectors"][str(tag)]["source_sha256"]
            blob = ir.encode_typed(source)[0]
            assert blob
            summary[key][tag] = dict(source_sha256=digest(source),ir_sha256=sha256(blob).hexdigest(),
                                      selectors=[8,24] if tag==8 else [tag])
            if not is_new:
                previous[tag]=source
                continue
            if tag==8:
                assert source==previous[tag]
                continue
            account = "goal" if tag==6 else "portfolio"
            reset = account+".bankrupt = 0\n"
            assert source.count(reset)==1 and reset+"invoke(" in source
            assert source.replace(reset,"").replace("bankrupt:u32","reserved:u32")==previous[tag]
            assert ir.encode_typed(previous[tag])[0]!=blob
            item, = [m for m in project["modules"] if m["output"]==name]
            schema = (ref/project["records"]).read_text()
            handler = (ref/item["handler"]).read_text()
            args = dict(handler=handler,record_source=schema,constants=(ref/project["constants"]).read_text(),
                        dispatcher=(ref/project["dispatcher"]).read_text(),profile=profiles[name])
            if "support" in item:
                args["support"] = json.dumps({k:(ref/f).read_text() for k,f in item["support"].items()})
            assert lower(**args)==source
            for part,old,new in (
                ("handler",".put 0 Rec.Portfolio.cleanWord",".put 8 Rec.Portfolio.cleanWord"),
                ("handler","Rec.Portfolio.cleanWord","Rec.Portfolio.bankruptWord"),
                ("handler","(.capital ","(.totalLockedMm "),
                ("record_source","Portfolio.marker.toUInt64","Portfolio.marker.toUInt64\n    ||| 1"),
            ):
                changed = args[part].replace(old,new)
                assert changed!=args[part],old
                rejected(lower,**{**args,part:changed})
        print(key,summary[key],flush=True)
    # A separate record, independent names and a distinct upper word.
    schema = """namespace Service.Layout
@[inline] def Receipt.reset : UInt64 := Receipt.marker.toUInt64
end Service.Layout"""
    types={"Receipt":("SALE","bad",[("magic","u32",0),("pending","u32",4),("total","u64",8)],16)}
    field,word=field_update("Receipt.Put.writes (.total n) (.put 0 Layout.Receipt.reset .nil)","Receipt","n")
    assert field=="total" and header_reset(schema,types,"Receipt",word)=="pending"
    rejected(header_reset,schema.replace("Receipt.marker","Item.marker"),types,"Receipt",word)
    rejected(field_update,"Receipt.Put.writes (.total m) (.put 0 Layout.Receipt.reset .nil)","Receipt","n")
    (out/"updates.json").write_text(json.dumps(summary,indent=2)+"\n")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
