"""Whole-dispatcher inventory and strict, atomic source generation."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import tempfile
from port_cli import clean, dispatch_target, lower, numeric_constant, require


def digest(text):
    return sha256(text.encode("utf8")).hexdigest()


def rows(dispatcher, constants):
    source = clean(dispatcher)
    tables = re.findall(r"^def rows : OpcodeRows :=\s*\[([^\]]+)\]\s*(?=^def )", source, re.M)
    require(len(tables) == 1, "expected a single dispatcher table")
    entries = {}
    for row in re.split(r"(?<=\))\s*,\s*(?=\()", tables[0].strip()):
        match = re.fullmatch(r"\(\s*([\w.]+)\s*,\s*([\w.]+)\s*\)", row)
        require(match, "invalid opcode row")
        n = int(match[1]) if match[1].isdecimal() else numeric_constant(clean(constants), match[1])
        require(0 <= n <= 255 and n not in entries, "invalid or duplicate opcode")
        entries[n] = {"operation": match[1], "entry": match[2], "generated": False}
    return entries


def read(root, filename):
    path = (root / filename).resolve()
    require(path.is_relative_to(root.resolve()) and path.is_file(), "file outside project or missing")
    return path.read_text(encoding="utf8")


def collect(manifest, root, additional=()):
    cfg = json.loads(manifest.read_text(encoding="utf8"))
    require(set(cfg) == {"records","constants","dispatcher","modules"}, "unknown project key")
    records, constants, dispatcher = [read(root, cfg[k]) for k in ("records","constants","dispatcher")]
    entries = rows(dispatcher, constants)
    sources = {}
    modules = list(cfg["modules"])
    for extra in additional:
        extension = json.loads(read(manifest.parent,extra))
        require(set(extension)=={"modules"} and isinstance(extension["modules"],list), "invalid extra module list")
        modules.extend(extension["modules"])
    for module in modules:
        require(set(module) <= {"handler","profile","linked","output","support","instance"}, "unknown module key")
        handler = read(root, module["handler"])
        profile_text = read(manifest.parent, module["profile"])
        profile = json.loads(profile_text)
        name = module["output"]
        require(re.fullmatch(r"[a-zA-Z_]\w*\.root", name) and name not in sources, "invalid output or collision")
        linked = module.get("linked", False)
        require(type(linked) is bool, "linked must be boolean")
        offer=profile.get("family")=="offer-call"
        walk=profile.get("family")=="passed-walk"
        require(walk==("instance" in module),"missing or extraneous instance")
        if offer:
            require(not linked and isinstance(module.get("support"),dict),"invalid offer support")
        elif walk:
            require(not linked and isinstance(module.get("support"),dict),"invalid walk support")
        elif profile.get("family") == "create-token":
            from port_token_init import creation_tag
            tags = [creation_tag(handler,dispatcher,constants)]
        elif profile.get("family") == "lookup-debit":
            from port_lookup import lookup_entry
            _, tag, _ = lookup_entry(clean(handler),clean(dispatcher),clean(constants),profile["module"])
            tags = [tag]
        elif profile.get("family") in ("debit","guarded"):
            from port_credit import dispatch_entries
            _, wrappers = dispatch_entries(handler, dispatcher, constants)
            if profile["family"] == "guarded":
                tags = [wrappers[profile["entry"]][0]]
            else:
                require(len(wrappers)==1,"multiple signed debit entries require a named export")
                tags = [next(iter(wrappers.values()))[0]]
        elif profile.get("family") == "credit":
            from port_credit import dispatch_entries
            _, wrappers = dispatch_entries(handler, dispatcher, constants)
            tags = [wrappers[n][0] for n in profile["entries"]]
        elif profile.get("family") == "record" and "entry" in profile:
            from port_records import record_target
            _, _, _, tag = record_target(handler,dispatcher,constants,profile)
            tags = [tag]
        else:
            _, _, tag = dispatch_target(handler, dispatcher, constants)
            tags = [tag]
        support = module.get("support")
        if isinstance(support,dict):
            support = json.dumps({k:read(root,path) for k,path in support.items()},ensure_ascii=False,sort_keys=True)
        elif support is not None:
            support = read(root,support)
        if offer:
            from port_offer_emit import generate
            tag,source=generate(handler,dispatcher,records,constants,json.loads(support),profile)
            tags=[tag]
        elif walk:
            from port_walk_emit import generate
            parts=json.loads(support)
            require(parts.keys()=={"wrapper","settle","portfolio"},"unknown callback modules")
            tag,source=generate(handler,parts["wrapper"],dispatcher,records,constants,
                                parts["settle"],parts["portfolio"],profile,module["instance"])
            tags=[tag]
        else:
            source = lower(handler, records, constants, profile, dispatcher=dispatcher, support=support,
                       linked_selector=tags[0] if linked else None)
        require(tags and len(tags) == len(set(tags)), "invalid selector set")
        for tag in tags:
            require(not entries[tag]["generated"], "duplicate generated selector")
            entries[tag].update(generated=True, output=name, linked_only=linked,
                            handler_sha256=digest(handler), profile_sha256=digest(profile_text),
                            support_sha256=digest(support) if support is not None else None,
                            source_sha256=digest(source))
        sources[name] = source
    missing = sorted(n for n,row in entries.items() if not row["generated"])
    return dict(dispatcher_sha256=digest(dispatcher), records_sha256=digest(records),
                constants_sha256=digest(constants), selectors=entries, missing=missing,
                complete=not missing), sources


def main(argv):
    p = argparse.ArgumentParser(prog="port_cli project", description=__doc__)
    p.add_argument("manifest", type=Path)
    p.add_argument("reference", type=Path)
    p.add_argument("--additional",action="append",default=[], metavar="FILE",
                   help="add a module list relative to the manifest directory. Duplicate selectors fail.")
    p.add_argument("--inventory", action="store_true",
                   help="emit supported files with an explicit incomplete inventory")
    p.add_argument("-o","--output", required=True, type=Path)
    a = p.parse_args(argv)
    report, sources = collect(a.manifest, a.reference, a.additional)
    require(not a.output.exists(), "output must be a new directory")
    if report["missing"] and not a.inventory:
        p.error("untranslated selectors: " + ", ".join(map(str,report["missing"])))
    a.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=a.output.parent) as temp:
        folder = Path(temp)/"out"
        folder.mkdir()
        for name, source in sources.items():
            (folder/name).write_text(source, encoding="utf8")
        (folder/"inventory.json").write_text(json.dumps(report, indent=2)+"\n",encoding="utf8")
        folder.rename(a.output)
    print("Generated", len(report["selectors"])-len(report["missing"]), "of", len(report["selectors"]),
          "dispatcher entries. Untranslated selectors:", report["missing"])
