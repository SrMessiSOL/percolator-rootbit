"""Derive a separate project for the reviewed 24-operation Lean revision.

The existing 23-operation profiles and worktree stay untouched. The default
manifest excludes the permissionless bounty. Opt in explicitly with
--include-bounty to generate the additional close from its own profile.
"""
import argparse
from pathlib import Path
import json
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"tools"))
from port_cli import clean, records, require
from port_project import digest, read, rows

BASE="c181504fb2c70973228c80f42039c1ab40f8b41e"
CANDIDATE="abe5eed176d2a18e48cf4c430c3c76d571fc74ee"
SCHEMA="425d3821f5df6d25474fb625ec6e63c6c673013f3bdc06adf3fdee816a000535"


def reviewed_layout(before,after):
    left,right=[records(clean(raw)) for raw in (before,after)]
    require(set(left)==set(right) and {"Market","Dex","Leg","Portfolio"}<=left.keys(),"missing records")
    require(left["Portfolio"][2][1]==("reserved","u32",4),"unexpected original portfolio")
    left["Portfolio"][2][1]=("bankrupt","u32",4)
    require(left==right,"unreviewed record layout")
    require(digest(after.strip())==SCHEMA,"unexpected candidate schema")


def derive(baseline,candidate,out,bounty=False):
    require(type(bounty) is bool,"invalid bounty mode")
    require(not out.exists(),"candidate project output must be new")
    for source,pin in ((baseline,BASE),(candidate,CANDIDATE)):
        git=["git","-C",str(source)]
        require(subprocess.check_output(git+["rev-parse","HEAD"],text=True).strip()==pin,"incorrect Lean revision")
        subprocess.run(git+["diff","--exit-code","HEAD","--","Percolator"],check=True)
    manifest=json.loads(read(HERE,"port-project.json"))
    old,new=[read(path,manifest["records"]) for path in (baseline,candidate)]
    reviewed_layout(old,new)
    previous,current=[rows(read(root,manifest["dispatcher"]),read(root,manifest["constants"]))
                      for root in (baseline,candidate)]
    require(len(previous)==23 and current.keys()-previous.keys()=={27}
            and all(current.get(k)==v for k,v in previous.items())
            and current[27]["operation"]=="IxOp.closeEmptied","unreviewed dispatcher")
    for extra in ("port-payouts.json","port-tuple-candidate.json","port-walk.json","port-offers.json"):
        manifest["modules"].extend(json.loads(read(HERE,extra))["modules"])
    if bounty:
        original, = [m for m in manifest["modules"] if m["profile"]=="port-close-account-profile.json"]
        require(original.get("linked") is True and current[27]["entry"]=="ClosePortfolio.closeEmptiedEntry",
                "unexpected bounty export")
        manifest["modules"].append(dict(original,profile="port-close-bounty.json",output="close_emptied.root"))
    profiles={}
    for m in manifest["modules"]:
        name=m["profile"]
        if name in profiles:
            continue
        cfg=json.loads(read(HERE,name))
        profiles[name]=cfg
        if cfg.get("family")=="offer-call":
            require(cfg["schema"]==digest(old.strip()),"unreviewed original offer schema")
            cfg["schema"]=SCHEMA
            continue
        elif name in ("port-close-account-profile.json","port-credit-collateral.json"):
            fields=cfg["fields"]
            if name=="port-close-account-profile.json":
                cfg["entry"]="closePortfolio"
        elif name in ("port-indexed.json","port-search.json"):
            fields=cfg["layouts"]["Portfolio"]["fields"]
        elif name=="port-lookup-debit.json":
            fields=cfg["layout"]["pfl"]["fields"]
        elif name=="port-walk-profile.json":
            fields=cfg["layout"]["Portfolio"]["fields"]
        else:
            continue
        require(fields.pop("reserved",None) in ("reserved","pad") and "bankrupt" not in fields,
                "unexpected ABI profile "+name)
        fields["bankrupt"]="bankrupt"
    out.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        scratch=Path(temp)/"profiles"
        scratch.mkdir()
        for name,cfg in {**profiles,"project.json":manifest}.items():
            (scratch/name).write_text(json.dumps(cfg,indent=2)+"\n",encoding="utf8")
        scratch.rename(out)
    return out/"project.json"


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline",type=Path)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--include-bounty",action="store_true")
    args=parser.parse_args()
    print(derive(args.baseline,args.candidate,args.out,bounty=args.include_bounty))
