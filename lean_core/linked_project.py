"""Verify a fresh full Port CLI artifact before checking fixed ABI promises.

The independent contracts describe one selected route. A complete dispatch
inventory binds every generated source and IR to the same supplied image.
"""
from hashlib import sha256
import json
import os
import re
import subprocess

PROJECT_PIN="2ef03425c13421145b0fc24e2ad89785360d8352"
CURRENT_CHECKOUT="a66f6565d4667b5d0f6ad265cfb5f8d6a6551c47"
PROJECT_ELF="fd602ab3bfd56dccb312eaf13187fcd0977f734f42d965d8ecf6399d5ba128ad"
REFERENCES={
    23:"c181504fb2c70973228c80f42039c1ab40f8b41e",
    24:"abe5eed176d2a18e48cf4c430c3c76d571fc74ee",
}
# Raw file digests in port_project.collect order below. The two revisions
# share the original tag numbers, but cannot share a dispatcher or image.
LEAN_INPUTS={
    23:("b27cec669c49165ab18f5371b78bae64753b31fa217b5c525a345e886c1a1ef6",
        "30658afe7273ae9eb30bec5214f082806525a484ac978af38597110849145292",
        "ef7de50153f309331e0ad5a22fb9de02e1bf901d04f7b81118fcff410f7c73d3"),
    24:("8c346ef5c8161bbd013de423b0f1489df9586628df06319cba3f816b4a8f2457",
        "77d93f36746a8e2457a16db09a035b71d9441496a7a8654736e01a1514d083b1",
        "8d977af79eca35f3ebf474cb6c16626ffb3e5d49ee6a0a93e59a30913a1a87eb"),
}
SCOPES={2:1,5:3,14:1,16:1,22:3}


def pins():
    """Only the producer job may select the new build, never its manifest."""
    compiler=os.environ.get("PROJECT24_COMPILER")
    digest=os.environ.get("PROJECT24_ELF_SHA256")
    if compiler is None and digest is None:
        return 23,PROJECT_PIN,PROJECT_ELF
    if not re.fullmatch(r"[0-9a-f]{40}",compiler or "") or not re.fullmatch(r"[0-9a-f]{64}",digest or ""):
        raise ValueError("both PROJECT24_COMPILER and PROJECT24_ELF_SHA256 are required")
    if compiler!=CURRENT_CHECKOUT or digest==PROJECT_ELF:
        raise ValueError("unexpected 24-selector compiler or historical image")
    return 24,compiler,digest


def portfolio_witness(source,project):
    """Apply the reviewed name change at data offset 4 to the independent witness."""
    if project is None or pins()[0]==23:
        return source
    assert source.count("reserved:u32")==1 and "bankrupt" not in source
    return source.replace("reserved:u32","bankrupt:u32").replace("portfolio.reserved = 0","portfolio.bankrupt = 0")


def check_revision(compiler,project,control_pin):
    if not __debug__:
        raise RuntimeError("certification requires enabled assertions")
    # Historical controls retain their original VM. Current proofs run on
    # an isolated checkout of exactly the revision that produced the image.
    pin=CURRENT_CHECKOUT if project is not None and pins()[0]==24 else control_pin
    actual=subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()
    assert actual==pin,("unexpected compiler revision",actual,pin)
    return actual


def provenance(project,verifier):
    if project is None:
        return {"compiler":verifier}
    count,compiler,_=pins()
    return {"compiler":compiler,"verifier":verifier,"core_selectors":count,"reference":REFERENCES[count]}


def _read(folder,name):
    path=folder/name
    assert path.is_file() and not path.is_symlink() and path.resolve().parent==folder,name
    return path.read_bytes()


def load_project(core,compiler,project,selector,witness):
    """Verify the full strict build and return the bytes read from program.elf."""
    from pathlib import Path
    import rb
    if not __debug__:
        raise RuntimeError("certification requires enabled assertions")
    assert compiler in Path(rb.__file__).resolve().parents
    folder=project.resolve(strict=True)
    assert folder.is_dir() and not (folder/"partial.elf").exists()
    meta=json.loads(_read(folder,"build.json"))
    inventory=json.loads(_read(folder,"inventory.json"))
    image=_read(folder,"program.elf")
    digest=sha256(image).hexdigest()
    count,builder,expected=pins()
    assert image.startswith(b"\x7fELF") and len(image)==meta["size"] and digest==meta["elf_sha256"]==expected
    tags=sorted(core.SELECTORS|({27} if count==24 else set()))
    assert len(tags)==count and selector in SCOPES and selector in tags
    assert meta["compiler"]==builder and meta["complete"] is True and meta["formal_equivalence"] is False
    assert meta["generated"]==tags and meta["manual"]==[]
    assert inventory["complete"] is True and inventory["missing"]==[]
    rows=inventory["selectors"]
    assert rows.keys()==meta["bindings"].keys()==set(map(str,tags))
    keys=("dispatcher_sha256","records_sha256","constants_sha256")
    assert tuple(inventory[k] for k in keys)==LEAN_INPUTS[count],"unexpected Lean project inputs"
    sources={}
    for tag,record in rows.items():
        assert record["generated"] is True,tag
        name=record["output"]
        assert re.fullmatch(r"[A-Za-z_]\w*\.root",name),name
        if name not in sources:
            sources[name]=_read(folder,name).decode("utf8")
        key=sha256(sources[name].encode("utf8")).hexdigest()
        binding=meta["bindings"][tag]
        assert record["source_sha256"]==binding["source"]==key,tag
        assert re.fullmatch(r"[0-9a-f]{64}",binding["ir"]),tag
        assert type(binding["offset"]) is int and 0<=binding["offset"]<len(image),tag
        for attr in ("handler_sha256","profile_sha256","support_sha256"):
            if attr!="support_sha256" or record[attr] is not None:
                assert re.fullmatch(r"[0-9a-f]{64}",record[attr]),(tag,attr)
    if count==24:
        bounty=rows["27"]
        assert bounty["operation"]=="IxOp.closeEmptied" and bounty["entry"]=="ClosePortfolio.closeEmptiedEntry"
        assert bounty["output"]=="close_emptied.root" and bounty["linked_only"] is True
        assert all(meta["bindings"][str(t)]["offset"]<meta["bindings"]["27"]["offset"] for t in core.SELECTORS)
    assert set(sources)=={p.name for p in folder.glob("*.root")}
    assert sources[rows[str(selector)]["output"]]==witness,"selected source differs from ABI witness"
    # build_port.py has just run check_bundle on this revision. Treat IR
    # hashes and offsets as build metadata. certify_linked verifies this ELF
    # directly from PC zero and never uses an offset from the manifest.
    print("Verified",count,"generated selector bindings on the supplied CLI image",digest,flush=True)
    return image,digest


def write_scopes(folder,selector,digest,reports):
    """Check each exact linked promise, independent of standalone results."""
    expected={sha256(path.read_bytes()).hexdigest() for path in folder.glob("*.promise")}
    assert len(expected)==len(reports)==SCOPES[selector]
    assert {r["promise_sha256"] for r in reports}==expected
    assert sha256((folder/"full-core.elf").read_bytes()).hexdigest()==digest
    for report in reports:
        assert report["selected_input_byte"]==selector and report["entry_pc"]==0
        assert report["elf_sha256"]==digest and report["image_kind"]=="supplied_full_elf"
        assert report["status"]=="proved"
        assert report["claims"]==dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved")
    (folder/"cli-scopes.json").write_text(json.dumps(reports,indent=2)+"\n")
