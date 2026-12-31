"""Check the linked fixed retirement sites and prove their fixed ABI scopes.

Run with the producer checkout, the pinned promise VM checkout, a
complete build_port.py candidate directory and a fresh output directory.
Pass --all-closes to also check the two stored-key policies.
"""
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import z3 as z

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent/"tools")]
from fixed_bounty_machine import prove
from generated_policy import plan

# The producing revision also models offset + base and aligned zero fills.
VERIFIER="a66f6565d4667b5d0f6ad265cfb5f8d6a6551c47"
SIZES=(0,3,128)


def matches(read,offset,key):
    return z.And(*(read(offset+8*i,8)==lane for i,lane in enumerate(key)))


def no_positions(read):
    return z.And(*(read(offset,8)==0 for offset in (104,112,120,128)),
                 *(read(136+96*i,1)==0 for i in range(8)))


def emptied(read,key):
    # A u32 equality here is independent of the emitted byte guards.
    return [(z.And(read(4,4)==1,no_positions(read)),119)]


def signed_portfolio(read,key):
    # The bankruptcy field is intentionally unrestricted for this policy.
    return [(matches(read,40,key),111),(no_positions(read),119)]


def public_market(read,key):
    # A resolved market has zero active legs, positive PnL, pool cash,
    # insurance, buffer and accrual. The fronted word is not one of them.
    empty=z.And(*(read(offset,8)==0 for offset in (352,376,360,368,392,400)))
    return [(read(4,1)==2,101),(matches(read,176,key),111),(empty,119)]


@dataclass(frozen=True)
class Retirement:
    marker: bytes
    width: int
    source: str
    recipient: str
    field: str
    offset: int
    policy: str
    guards: object


CONTRACTS={
    27:Retirement(b"PFLO",904,"portfolio","beneficiary","bankrupt",4,"bounty",emptied),
    19:Retirement(b"PFLO",904,"portfolio","beneficiary","trader",40,"signed",signed_portfolio),
    26:Retirement(b"MKTP",472,"market","destination","rent_to",176,"refund",public_market),
}


def site_path(output,tag):
    return output/("linked-site.json" if tag==27 else f"linked-site-{tag}.json")


def pin(folder,revision):
    sha=subprocess.check_output(["git","-C",str(folder),"rev-parse","HEAD"],text=True).strip()
    assert sha==revision,(sha,revision)
    sys.path.insert(0,str(folder.resolve()))
    import rb
    assert folder.resolve() in Path(rb.__file__).resolve().parents


def linked_site(compiler,project,output,tags):
    """Use only the producing checkout to check the exact linked recipe."""
    from build_port import CURRENT_COMPILER,BASE,CANDIDATE
    pin(compiler,CURRENT_COMPILER)
    from rb.checks.check_bundle import check_bundle
    meta=json.loads((project/"build.json").read_text())
    inventory=json.loads((project/"inventory.json").read_text())
    assert meta["compiler"]==CURRENT_COMPILER and meta["reference"]==CANDIDATE and meta["profile_base"]==BASE
    assert meta["complete"] is True and meta["manual"]==[] and not (project/"partial.elf").exists()
    sources={path.name:path.read_bytes().decode("utf8") for path in project.glob("*.root")}
    routes,options=plan(inventory,sources)
    from port_link import register_options
    assert meta["optimization"]==register_options()
    options.update(register_options())
    assert len(routes)==24 and sorted(tag for tag,_ in routes)==meta["generated"]
    image=(project/"program.elf").read_bytes()
    digest=sha256(image).hexdigest()
    assert meta["size"]==len(image) and meta["elf_sha256"]==digest
    checked=check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
    assert checked["elf_sha256"]==digest
    bindings={}
    for handler in checked["handlers"]:
        for tag in handler["selectors"]:
            assert str(tag) not in bindings
            row=inventory["selectors"][str(tag)]
            bindings[str(tag)]=dict(ir=handler["ir_sha256"],offset=handler["start"],source=row["source_sha256"])
    assert bindings==meta["bindings"] and len(bindings)==24
    for tag in tags:
        contract=CONTRACTS[tag]
        route,=[h for h in checked["handlers"] if h["selectors"]==[tag]]
        site=route["fixed_close"]
        assert site["public_bounty"]==(contract.policy=="bounty")
        assert site["public_refund"]==(contract.policy=="refund")
        assert site["recipient_signer"]==(contract.policy=="signed")
        assert (site["account"],site["recipient"],site["authority"])==(
            contract.source,contract.recipient,contract.field)
        assert (site["data_bytes"],site["authority_offset"],site["authority_width"])==(
            contract.width,88+contract.offset,1 if contract.policy=="bounty" else 32)
        assert site["zero_range"]==[40,88+contract.width] and site["credit_range"]==[72,80]
        result=dict(compiler=CURRENT_COMPILER,reference=CANDIDATE,elf_sha256=digest,selector=tag,
                    binding=bindings[str(tag)],fixed_close=site,checked_selectors=len(bindings))
        site_path(output,tag).write_text(json.dumps(result,indent=2)+"\n")
    print("Checked retirement sites and 24 source bindings",digest,flush=True)


def certify_scope(vm,image,tag,output):
    contract=CONTRACTS[tag]
    site=json.loads(site_path(output,tag).read_text())
    assert sha256(image).hexdigest()==site["elf_sha256"]
    reports=[]
    for size in SIZES:
        report=prove(vm,image,selector=tag,source_size=contract.width,recipient_size=size,
                     marker=contract.marker,signer_required=contract.policy=="signed",guards=contract.guards)
        report.update(elf_sha256=site["elf_sha256"],elf_bytes=len(image),
                      source_sha256=site["binding"]["source"],compiler=site["compiler"],verifier=VERIFIER)
        reports.append(report)
        print("Proved retirement",tag,"recipient size",size,report["exits"],"exits",flush=True)
    result=dict(selector=tag,reference=site["reference"],elf_sha256=site["elf_sha256"],scopes=reports,
                verifier=VERIFIER,compiler=site["compiler"],formal_equivalence=False,
                contract_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                machine_sha256=sha256((HERE/"fixed_bounty_machine.py").read_bytes()).hexdigest(),
                scope="Distinct full loader records, one-byte selector, symbolic permissions, owners, "
                      "balances and source data, valid clock and zero fill, sufficient compute. "
                      "Success iff eligible, first return status, exact credit and clear, one event on "
                      "success, no writes or event on rejection. Excludes malformed layouts, arbitrary "
                      "beneficiary sizes, transaction rollback and general equivalence to Lean.")
    (output/f"selector{tag}.json").write_text(json.dumps(result,indent=2)+"\n")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler",type=Path)
    parser.add_argument("verifier",type=Path)
    parser.add_argument("project",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--all-closes",action="store_true")
    parser.add_argument("--linked-site",action="store_true",help=argparse.SUPPRESS)
    args=parser.parse_args()
    tags=list(CONTRACTS) if args.all_closes else [27]
    if args.linked_site:
        return linked_site(args.compiler,args.project,args.output,tags)
    args.output.mkdir(parents=True,exist_ok=False)
    # The proof VM must not inherit any producer-side modules.
    subprocess.run([sys.executable,"-I",str(Path(__file__).resolve()),"--linked-site",*sys.argv[1:]],check=True)
    verifier=args.verifier
    pin(verifier,VERIFIER)
    from rb.checks import promise_vm as vm
    image=(args.project/"program.elf").read_bytes()
    for tag in tags:
        certify_scope(vm,image,tag,args.output)
    print("Proved",len(tags)*len(SIZES),"fixed extents on",sha256(image).hexdigest(),flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    main()
