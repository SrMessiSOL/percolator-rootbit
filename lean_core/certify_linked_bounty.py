"""Check the linked public retirement site and prove its fixed ABI scopes.

Run with the producer checkout, the independent promise VM checkout, a
complete build_port.py candidate directory and a fresh output directory.
"""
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

VERIFIER="449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"
SIZES=(0,3,128)


def eligibility(lamports,read):
    # ClosePortfolio.closeEmptied and the reviewed packed Portfolio/Leg
    # layout. A u32 equality here is independent of the emitted byte guards.
    return z.And(lamports!=0,read(0,4)==int.from_bytes(b"PFLO","little"),read(4,4)==1,
                 *(read(offset,8)==0 for offset in (104,112,120,128)),
                 *(read(136+96*i,1)==0 for i in range(8)))


def pin(folder,revision):
    sha=subprocess.check_output(["git","-C",str(folder),"rev-parse","HEAD"],text=True).strip()
    assert sha==revision,(sha,revision)
    sys.path.insert(0,str(folder.resolve()))
    import rb
    assert folder.resolve() in Path(rb.__file__).resolve().parents


def linked_site(compiler,project,output):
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
    route,=[h for h in checked["handlers"] if h["selectors"]==[27]]
    site=route["fixed_close"]
    assert site["public_bounty"] and not site["public_refund"] and not site["recipient_signer"]
    assert (site["account"],site["recipient"],site["authority"])==("portfolio","beneficiary","bankrupt")
    assert (site["data_bytes"],site["authority_offset"],site["authority_width"])==(904,92,1)
    assert site["zero_range"]==[40,992] and site["credit_range"]==[72,80]
    result=dict(compiler=CURRENT_COMPILER,reference=CANDIDATE,elf_sha256=digest,selector=27,
                binding=bindings["27"],fixed_close=site,checked_selectors=len(bindings))
    (output/"linked-site.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Checked public retirement and 24 source bindings",digest,flush=True)


def main(compiler,verifier,project,output):
    output.mkdir(parents=True,exist_ok=False)
    # The proof VM must not inherit any producer-side modules.
    subprocess.run([sys.executable,"-I",str(Path(__file__).resolve()),"--linked-site",
                    str(compiler),str(project),str(output)],check=True)
    site=json.loads((output/"linked-site.json").read_text())
    pin(verifier,VERIFIER)
    from rb.checks import promise_vm as vm
    image=(project/"program.elf").read_bytes()
    assert sha256(image).hexdigest()==site["elf_sha256"]
    reports=[]
    for size in SIZES:
        report=prove(vm,image,selector=27,source_size=904,recipient_size=size,eligibility=eligibility)
        report.update(elf_sha256=site["elf_sha256"],elf_bytes=len(image),
                      source_sha256=site["binding"]["source"],compiler=site["compiler"],verifier=VERIFIER)
        reports.append(report)
        print("Proved public retirement, beneficiary size",size,report["exits"],"exits",flush=True)
    result=dict(selector=27,reference=site["reference"],elf_sha256=site["elf_sha256"],scopes=reports,
                verifier=VERIFIER,compiler=site["compiler"],formal_equivalence=False,
                contract_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                machine_sha256=sha256((HERE/"fixed_bounty_machine.py").read_bytes()).hexdigest(),
                scope="Distinct full loader records, one-byte selector, symbolic permissions, owners, "
                      "balances and source data, valid clock and zero fill, sufficient compute. "
                      "Success iff eligible, exact credit and source clear, one event on success, "
                      "no writes or event on rejection. Excludes exact error codes, arbitrary beneficiary "
                      "sizes, transaction rollback and general equivalence to the Lean program.")
    (output/"selector27.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Proved",len(reports),"fixed beneficiary extents",site["elf_sha256"],flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    if sys.argv[1:2]==["--linked-site"]:
        linked_site(*map(Path,sys.argv[2:]))
    else:
        main(*map(Path,sys.argv[1:]))
