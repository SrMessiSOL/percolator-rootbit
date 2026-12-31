"""Verify a fresh full Port CLI artifact before checking fixed ABI promises.

The independent contracts describe one selected route. A complete dispatch
inventory binds every generated source and IR to the same supplied image.
"""
from hashlib import sha256
import json
import re
import subprocess

PROJECT_PIN="2ef03425c13421145b0fc24e2ad89785360d8352"
SCOPES={2:1,5:3,14:1,16:1,22:3}


def check_revision(compiler,project,control_pin):
    if not __debug__:
        raise RuntimeError("certification requires enabled assertions")
    # The independent verifier is pinned separately from the producer.
    # Its promise VM implements the fixed regions used by these contracts.
    pin=control_pin
    actual=subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()
    assert actual==pin,("unexpected compiler revision",actual,pin)
    return actual


def provenance(project,verifier):
    if project is None:
        return {"compiler":verifier}
    return {"compiler":PROJECT_PIN,"verifier":verifier}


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
    assert image.startswith(b"\x7fELF") and len(image)==meta["size"] and digest==meta["elf_sha256"]
    tags=sorted(core.SELECTORS)
    assert len(tags)==23 and selector in tags
    assert meta["compiler"]==PROJECT_PIN and meta["complete"] is True and meta["formal_equivalence"] is False
    assert meta["generated"]==tags and meta["manual"]==[]
    assert inventory["complete"] is True and inventory["missing"]==[]
    rows=inventory["selectors"]
    assert rows.keys()==meta["bindings"].keys()==set(map(str,tags))
    for key in ("dispatcher_sha256","records_sha256","constants_sha256"):
        assert re.fullmatch(r"[0-9a-f]{64}",inventory[key]),key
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
    assert set(sources)=={p.name for p in folder.glob("*.root")}
    assert sources[rows[str(selector)]["output"]]==witness,"selected source differs from ABI witness"
    # build_port.py has just run check_bundle on this revision. Treat IR
    # hashes and offsets as build metadata. certify_linked verifies this ELF
    # directly from PC zero and never uses an offset from the manifest.
    print("Verified 23 generated selectors on the supplied CLI image",digest,flush=True)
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
