"""Build the Core project with the Rootbit Port CLI, preserving its caller-supplied ABI policy."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent/"tools")]
from port_project import collect
from port_link import build, register_options
from project_candidate import derive, CANDIDATE, BASE

CURRENT_COMPILER="a66f6565d4667b5d0f6ad265cfb5f8d6a6551c47"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference",type=Path)
    parser.add_argument("--candidate",type=Path,help="build all 24 operations from the reviewed Lean update")
    parser.add_argument("-o","--output",type=Path,required=True)
    parser.add_argument("--allow-partial",action="store_true",help="explicitly include the manual handlers listed in build.json")
    parser.add_argument("--additional",action="append",default=[],help="additional module list in the profile directory")
    args=parser.parse_args()
    if not __debug__ or args.output.exists():
        parser.error("assertions and an unused output path are required")
    modules=["port-payouts.json","port-tuple-candidate.json","port-walk.json",*args.additional]
    if not args.allow_partial and "port-offers.json" not in modules:
        modules.append("port-offers.json")
    if args.candidate:
        if args.allow_partial or args.additional:
            parser.error("the reviewed update requires the full pinned profile")
        with tempfile.TemporaryDirectory() as tmp:
            manifest=derive(args.reference,args.candidate,Path(tmp)/"profiles",bounty=True)
            inventory,sources=collect(manifest,args.candidate)
        if set(map(int,inventory["selectors"]))!={0,2,*range(4,18),19,*range(21,28)}:
            parser.error("unexpected dispatcher in reviewed update")
    else:
        inventory,sources=collect(HERE/"port-project.json",args.reference,modules)
    if inventory["missing"] and not args.allow_partial:
        parser.error("untranslated selectors: "+str(inventory["missing"]))
    compiler=Path(os.environ.get("ROOTBIT_HOME",HERE.parents[1]/"rootbit")).resolve()
    revision=subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()
    if args.candidate and revision!=CURRENT_COMPILER:
        parser.error("updated project needs the reviewed compiler")
    if revision not in (CURRENT_COMPILER,"449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a","8e9d1820617833bec9a7260a8fb23917e7ae7504","542e5aa8ab029565c204ae90226eac12cf3fa593","2ef03425c13421145b0fc24e2ad89785360d8352"):
        parser.error("unrecognized compiler revision")
    sys.path.insert(0,str(compiler))
    if inventory["complete"]:
        from generated_policy import plan
        routes,options=plan(inventory,sources)
    else:
        import integrated
        routes,options=integrated.plan()
        options["field_ranges"]=True
    if args.candidate:
        options.update(register_options())
    image,result=build(inventory,sources,routes,options,partial=args.allow_partial)
    result["compiler"]=revision
    if args.candidate:
        result.update(reference=CANDIDATE,profile_base=BASE,optimization=register_options())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
        work=Path(tmp)/"result"
        work.mkdir()
        for name,source in sources.items():
            (work/name).write_text(source,encoding="utf8")
        (work/("partial.elf" if result["manual"] else "program.elf")).write_bytes(image)
        for stem,data in (("inventory",inventory),("build",result)):
            (work/(stem+".json")).write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
        work.rename(args.output)
    print("Generated",result["generated"],"manual",result["manual"],"ELF",result["elf_sha256"])


if __name__=="__main__":
    main()
