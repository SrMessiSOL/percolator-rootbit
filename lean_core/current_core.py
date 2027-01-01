"""Generate the Core project against the reviewed be20f92 source tree.

Normalize renamed fields in the frontend, without editing either checkout.
The physical layout and numeric selector table must match. Every handler,
including the full withdrawal and the two buffer rules, is re-lowered. No generated body is copied.
"""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"tools")]
from build_port import CANDIDATE
from generated_policy import plan
from port_cli import clean, records, require
from port_link import build, register_options
from port_project import collect, digest, read, rows
from project_candidate import derive

UPSTREAM = "be20f92b596b5ed8779714cc9aa4f4eb62838234"
CORE_DIGEST = "1c5840cd5428aad17eadea6dc330c897bf655125bdcfa628acbbe32855333eca"
CURRENT_COMPILER = "4b04e05303637a2022983064b459e2f7afeb2dd3"
ROOTBIT_DIGEST = "2c58ea740002116d91e34e57f17c52fb7e25d2eaeaa775974c60fc9397b6a6dc"
STANDARD_DIGEST = "07b91d6304a0eb95c2764bdcc126e78deafcdccbee8820cba9b27338e28fce7e"
TAGS = [0, 2, *range(4,18), 19, *range(21,28)]
ALIASES = (
    ("crossMarginBacked","insured"), ("bankruptcyBacked","buffered"),
    ("crossMarginLent","insFronted"),
    ("crossMarginBuffer","insurance"), ("CrossMarginBuffer","Insurance"),
    ("bankruptcyBuffer","buffer"), ("BankruptcyBuffer","Buffer"),
)


def verify_image(meta, image):
    require(meta["elf_sha256"] == sha256(image).hexdigest() == ROOTBIT_DIGEST,
            "unexpected linked program")
    require(meta.get("owner_reply") == {"23":["matcher_program","context"]} and
            meta.get("standard_sha256") == STANDARD_DIGEST, "unexpected reply policy")


def normalize(text):
    # Only identifier fragments. Never substitute constants or strings.
    def rewrite(m):
        name = m[0]
        if name.startswith('"'):
            return name
        for old, new in ALIASES:
            name = name.replace(old, new)
        return name
    return re.sub(r'"(?:\\.|[^"\\])*"|[A-Za-z_]\w*', rewrite, text)


def original(checkout, path):
    text = read(checkout, path)
    blob = subprocess.check_output(["git","-C",str(checkout),"show","HEAD:"+path])
    require(text.encode() == blob, "changed upstream input: " + path)
    return text


def pin(checkout, expected):
    rev = subprocess.check_output(["git","-C",str(checkout),"rev-parse","HEAD"],text=True).strip()
    require(rev == expected, "unexpected checkout " + str(checkout))


def write(path, data):
    path.write_text(json.dumps(data,indent=2,ensure_ascii=False)+"\n",encoding="utf8")


def project(manifest, previous, upstream, output):
    spec = json.loads(manifest.read_bytes())
    paths = {spec[k] for k in ("dispatcher","records","constants")}
    for m in spec["modules"]:
        paths.add(m["handler"])
        support = m.get("support", {})
        paths.update([support] if isinstance(support,str) else support.values())
    normalized = output/"normalized"
    info = {}
    for path in sorted(paths):
        src = original(upstream, path)
        translated = normalize(src)
        file = normalized/path
        file.parent.mkdir(parents=True,exist_ok=True)
        file.write_text(translated,encoding="utf8")
        info[path] = dict(original=digest(src),normalized=digest(translated))
    prior = records(clean(read(previous, spec["records"])))
    require(prior == records(clean(read(normalized, spec["records"]))), "record ABI drift")
    def table(root):
        return rows(read(root,spec["dispatcher"]),read(root,spec["constants"]))
    old, new, adapted = map(table,(previous,upstream,normalized))
    require(sorted(new)==TAGS and old==adapted and
            all(normalize(new[t]["operation"])==old[t]["operation"]
                and normalize(new[t]["entry"])==old[t]["entry"] for t in TAGS), "dispatch drift")

    for m in spec["modules"]:
        profile = manifest.parent/m["profile"]
        cfg = json.loads(profile.read_bytes())
        if cfg.get("family")=="offer-call":
            # The reviewed reader pins the exact text including comments.
            # Permit only the same sequence of non-comment tokens.
            for key, path in (("handler",m["handler"]),("shared",m["support"]["TradeRecords"]),
                              ("schema",spec["records"])):
                before, after = [read(p,path) for p in (previous,normalized)]
                require(digest(before.strip())==cfg[key], "previous offer pin " + path)
                lex = lambda text: re.findall(r'"(?:\\.|[^"\\])*"|\w+|[^\w\s]',clean(text))
                require(lex(before)==lex(after), "unreviewed offer change " + path)
                cfg[key] = digest(after.strip())
            write(profile,cfg)
        elif m["profile"]=="port-guarded-buffer.json":
            market = cfg["layout"]["mkt"]
            market["fields"].update(rawBasisLong="long_raw",rawBasisShort="short_raw")
            require(market["gaps"].pop("rawBasisLong")=="open_counts","unexpected raw basis")
            market["gaps"]["activeLegs"]="open_counts"
            write(profile,cfg)
    write(output/"upstream.json", dict(reference=UPSTREAM, files=info, selectors=new,
                                      aliases=ALIASES, formal_equivalence=False))
    return normalized


def main(base, previous, upstream, out):
    require(__debug__ and not out.exists(), "need assertions and a fresh output directory")
    compiler = Path(os.environ["ROOTBIT_HOME"]).resolve()
    sys.path.insert(0,str(compiler))
    pin(compiler,CURRENT_COMPILER)
    pin(upstream,UPSTREAM)
    pin(previous,CANDIDATE)
    import rb
    require(compiler in Path(rb.__file__).resolve().parents, "unexpected Rootbit import")
    out.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        manifest = derive(base,previous,Path(temp)/"profiles",bounty=True)
        old, _ = collect(manifest,previous)
        dest = Path(temp)/"project"
        dest.mkdir()
        normalized = project(manifest,previous,upstream,dest)
        inventory, sources = collect(manifest,normalized)
        require(inventory["complete"] and not inventory["missing"], "incomplete project")
        changed = [t for t in TAGS if old["selectors"][t]["source_sha256"] !=
                   inventory["selectors"][t]["source_sha256"]]
        print("Regenerated source differences against abe5eed",changed,flush=True)
        require(changed == [7, 12, 25], "unexpected changes relative to the previous Core")
        routes, options = plan(inventory,sources)
        options.update(register_options())
        ordinary, standard = build(inventory,sources,routes,options)
        require(standard["elf_sha256"] == sha256(ordinary).hexdigest() == STANDARD_DIGEST,
                "default owner policy changed")
        # The matcher supplies untrusted bytes. Only this generated route
        # accepts a reply without a second owner assertion on its context.
        matcher = sources[inventory["selectors"][23]["output"]]
        options["owner_replies"] = {matcher: ("matcher_program","context")}
        image, meta = build(inventory,sources,routes,options)
        meta.update(owner_reply={"23":["matcher_program","context"]},
                    standard_sha256=STANDARD_DIGEST)
        require(meta["complete"] and meta["generated"]==TAGS and not meta["manual"], "strict build")
        verify_image(meta, image)
        meta.update(reference=UPSTREAM, compiler=CURRENT_COMPILER, optimization=register_options(),
                    prior=CANDIDATE, source_changes=changed, formal_equivalence=False)
        write(dest/"build.json",meta)
        write(dest/"inventory.json",inventory)
        from certify_dispatch import table, scan_lemma, verify
        actual, page = table(upstream)
        require(actual == options["dispatch_order"] == TAGS, "audit or dispatch table changed")
        scan_lemma()
        sites, reject = verify(list(struct.iter_unpack("<BBhi", image[120:])),actual)
        write(dest/"dispatch.json", dict(selectors=actual, audit_sha256=page,
              elf_sha256=meta["elf_sha256"], comparisons=sites, rejection=reject))
        template = (HERE/"CoreListed.lean.in").read_text()
        entries = ",\n   ".join(f"({op}, run {op})" for op in actual)
        require(template.count("@ENTRIES@")==1, "dispatcher template")
        (dest/"CoreListed.lean").write_text(template.replace("@ENTRIES@",entries))
        for name, source in sources.items():
            (dest/name).write_text(source,encoding="utf8")
        (dest/"program.elf").write_bytes(image)
        dest.rename(out)
    print("Re-lowered the 24 reviewed Core entries",UPSTREAM,meta["elf_sha256"])


if __name__=="__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
