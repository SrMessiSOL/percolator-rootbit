"""Join evidence for one strict 24-operation build. Run after certify_project.sh.

The input is the current job's fill directory. The producer's expected hash
and revision come from the workflow, never from the downloaded manifest.
This is a consistency check on evidence, not a fresh proof of every claim.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from certify_dispatch import verify as verify_dispatch
from linked_project import LEAN_INPUTS, REFERENCES, pins
from source_walk_close import FILES, PINS

TAGS = [0,2,*range(4,18),19,*range(21,28)]
VERIFIER = "a66f6565d4667b5d0f6ad265cfb5f8d6a6551c47"
CLAIMS = dict.fromkeys(("OnlyIf","Works","Effect","Event"),"proved")
SIZES = [0,3,128]
FIXED = {
    2:[dict(mint=82,oracle=0)],
    5:[dict(owner=n) for n in SIZES],
    14:[{}],
    16:[{}],
    22:[dict(authority=a,context=b) for a,b in ((0,0),(3,19),(128,1))],
}
CLOSE = {19:(904,"trader"),26:(472,"rent_to"),27:(904,"bankrupt")}


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def unique(pairs):
    obj = dict(pairs)
    check(len(obj)==len(pairs),"duplicate JSON key")
    return obj


def read(path):
    return json.loads(path.read_bytes(),object_pairs_hook=unique)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def generation(project,build,index,expected,compiler):
    inventory = read(project/"inventory.json")
    image = (project/"program.elf").read_bytes()
    check(not (project/"partial.elf").exists() and image.startswith(b"\x7fELF")
          and sha256(image).hexdigest()==expected==build["elf_sha256"]==index["candidate_sha256"]
          and len(image)==build["size"],"wrong program image")
    check(build["compiler"]==index["compiler"]==compiler
          and build["reference"]==index["reference"]==REFERENCES[24]
          and build["profile_base"]==REFERENCES[23]
          and build["formal_equivalence"] is index["formal_equivalence"] is False,
          "unexpected build provenance")
    check(build["complete"] is inventory["complete"] is True and build["manual"]==inventory["missing"]==[]
          and build["generated"]==TAGS and inventory["selectors"].keys()==build["bindings"].keys()
          ==index["rows"].keys()==set(map(str,TAGS)),"missing or extra selector")
    keys = ("dispatcher_sha256","records_sha256","constants_sha256")
    check(tuple(inventory[k] for k in keys)==LEAN_INPUTS[24],"different Lean inputs")
    outputs = set()
    for tag,row in index["rows"].items():
        record = inventory["selectors"][tag]
        binding = build["bindings"][tag]
        name = record["output"]
        check(re.fullmatch(r"[A-Za-z_]\w*\.root",name) and name==row["output"]
              and row["generated"] is record["generated"] is True and row["binding"]==binding
              and row["entry"]==record["entry"] and "IxOp."+row["operation"]==record["operation"]
              and row["implementation"]["sha256"]==record["handler_sha256"]
              and row["review_locations"] and re.fullmatch("[a-f0-9]{64}",row["promises"]["sha256"])
              and digest(project/name)==record["source_sha256"]==binding["source"]
              and re.fullmatch("[a-f0-9]{64}",binding["ir"]) and 0<=binding["offset"]<len(image),
              "source or review mismatch for "+tag)
        outputs.add(name)
    check(outputs=={p.name for p in project.glob("*.root")},"unindexed generated source")
    return image


def supplementary(root,build,index,image):
    dispatch = read(root/"project/only-listed.json")
    walk,thin = read(root/"walk-close.json"),read(root/"thin-lock.json")
    for report in (dispatch,walk,thin):
        check(report["compiler"]==build["compiler"] and report["reference"]==build["reference"]
              and report["formal_equivalence"] is False and report["scope"],"evidence provenance")
    shared = {item["path"]:item["sha256"] for item in index["shared"]}
    check(len(shared)==len(index["shared"])==5 and
          set(shared)=={f"Percolator/Core/Audit/{k}.lean" for k in ("Program","Headline","Never","Exit","CloseThin")},
          "missing audit surface")
    sites,bad = verify_dispatch(list(struct.iter_unpack("<BBhi",image[120:])),TAGS)
    check(dispatch["claim"]=="OnlyListed" and dispatch["entry_pc"]==0 and dispatch["selectors"]==TAGS
          and dispatch["comparison_pcs"]==sites and dispatch["rejection_pc"]==bad
          and dispatch["elf_sha256"]==build["elf_sha256"] and dispatch["empty"] is True
          and dispatch["absent_bytes"]==232 and dispatch["mutants_rejected"]==4
          and dispatch["audit_sha256"]==shared["Percolator/Core/Audit/Program.lean"],"dispatch coverage")
    for report in (walk,thin):
        check(report["build_elf_sha256"]==build["elf_sha256"] and report["assumptions"]
              and report["excludes"],"incomplete conditional source report")
    hashes = {str(t):v for t,(_,v) in PINS.items()}
    check(walk["source_sha256"]==hashes=={t:build["bindings"][t]["source"] for t in ("10","12")}
          and walk["reviewed"]==FILES and len(set(walk["checks"]))==4
          and thin["selector"]==12 and thin["source_sha256"]==hashes["12"]
          and thin["reviewed"]["Audit/CloseThin"]==shared["Percolator/Core/Audit/CloseThin.lean"]
          and thin["reviewed"]["Audit/Portfolio"]==FILES["Audit/Portfolio"]
          and thin["reviewed"]["Audit/Positions"]==FILES["Audit/Positions"]
          and re.fullmatch("[a-f0-9]{64}",thin["reviewed"]["Proofs/ThinLock"])
          and thin["claims"]==["ThinLock bounds","active young survivor disjunction",
                              "eight-slot paid coverage with no free capital"],"walk source mismatch")
    return dispatch,walk,thin


def fixed(folder,tag,build):
    raw = folder/("selector14-linked.json" if tag==14 else f"selector{tag}.json")
    parent = read(raw)
    path = folder/"cli-scopes.json"
    reports = read(path)
    check(parent["selector"]==tag and parent["core_selectors"]==24 and parent["verifier"]==VERIFIER
          and parent["reference"]==build["reference"] and parent["compiler"]==build["compiler"]
          and digest(folder/"full-core.elf")==build["elf_sha256"],f"{tag} verifier provenance")
    if tag==14:
        originals = [parent["linked_elf"]]
    elif tag==16:
        originals = [parent["results"]["linked"]]
    elif tag==2:
        originals = [parent["scopes"]["linked"]]
        parts = originals[0]["refund_partition_exits"]
        check(len(parts)==5 and sum(parts)==originals[0]["exits"]
              and originals[0]["coverage"]=="proved","incomplete refund partition")
    else:
        originals = [s["linked"] for s in parent["scopes"]]
    contracts = list(folder.glob("*.promise"))
    check(originals==reports and [r["metadata_account_sizes"] for r in reports]==FIXED[tag]
          and len({r["promise_sha256"] for r in reports})==len(contracts)==len(reports)
          and {digest(f) for f in contracts}=={r["promise_sha256"] for r in reports},
          f"{tag} scope or promise mismatch")
    for contract in contracts:
        header = contract.read_text().splitlines()[0]
        match = re.fullmatch(r"source ([\w-]+\.root)",header)
        check(match and digest(folder/match[1])==build["bindings"][str(tag)]["source"],
              f"{tag} ABI witness mismatch")
    if tag==5:
        check(all(r["prefix_tail_bytes"]=={"portfolio":832} for r in reports),"wrong portfolio tail")
    return path,reports,VERIFIER


def retirement(folder,tag,build):
    path = folder/f"selector{tag}.json"
    parent = read(path)
    site = read(folder/("linked-site.json" if tag==27 else f"linked-site-{tag}.json"))
    for report in (parent,site):
        check(report["selector"]==tag and all(report[k]==build[k] for k in ("elf_sha256","compiler","reference")),
              f"{tag} retirement provenance")
    width,authority = CLOSE[tag]
    rule = site["fixed_close"]
    check(site["checked_selectors"]==24 and site["binding"]==build["bindings"][str(tag)]
          and rule["data_bytes"]==width and rule["authority"]==authority
          and rule["recipient_signer"]==(tag==19) and rule["public_refund"]==(tag==26)
          and rule["public_bounty"]==(tag==27) and rule["zero_range"]==[40,88+width]
          and rule["credit_range"]==[72,80],f"{tag} close policy")
    scopes = parent["scopes"]
    check(parent["contract_sha256"]==digest(HERE/"certify_linked_bounty.py")
          and parent["machine_sha256"]==digest(HERE/"fixed_bounty_machine.py")
          and parent["formal_equivalence"] is False and parent["verifier"]==build["compiler"]
          and [s["recipient_size"] for s in scopes]==SIZES
          and all(s["coverage"]==s["first_error"]=="proved" and s["source_size"]==width
                  and s["compiler"]==s["verifier"]==parent["verifier"] for s in scopes),
          f"{tag} retirement scope")
    return path,scopes,parent["verifier"]


def main(root):
    count,compiler,expected = pins()
    check(count==24,"expected current producer pins")
    project,certs = root/"project",root/"cli-certificates"
    build,index = read(project/"build.json"),read(project/"review-index.json")
    image = generation(project,build,index,expected,compiler)
    dispatch,walk,thin = supplementary(root,build,index,image)
    machine = {}
    for tag in sorted(FIXED.keys()|CLOSE.keys()):
        path,scopes,verifier = (fixed(certs/str(tag),tag,build) if tag in FIXED
                                else retirement(certs/"retirements",tag,build))
        for s in scopes:
            check(s["status"]=="proved" and s["claims"]==CLAIMS and s["entry_pc"]==0
                  and s["selected_input_byte"]==tag and s["image_kind"]=="supplied_full_elf"
                  and s["elf_sha256"]==expected and s["elf_bytes"]==len(image) and s["exits"]>0
                  and s["source_sha256"]==build["bindings"][str(tag)]["source"],
                  f"{tag} incomplete machine claims")
        machine[tag] = dict(count=len(scopes),verifier=verifier,report=path.relative_to(certs).as_posix(),
                            report_sha256=digest(path),claims=CLAIMS)
    resolution = read(certs/"16/resolve-conservation.json")
    check(resolution["status"]=="proved" and resolution["partitions"]==16
          and resolution["negative_control"]=="sat" and resolution["linked_elf_sha256"]==expected
          and resolution["promise_sha256"]==digest(certs/"16/resolve_market.promise"),"Resolve invariant")
    missing = sorted(set(TAGS)-machine.keys())
    total = sum(item["count"] for item in machine.values())
    reports = root/"reports"
    history = read(reports/"mixed-history.json")
    group = {"history-transfers.json","walk-funds.json","history-trades.json","history-resolution.json"}
    check(history["fixed_effects_required"]==sorted(machine) and history["selectors"]==TAGS
          and history["status"]=="proved" and history["conserved"] is history["signed_outflow"] is True
          and history["formal_equivalence"] is history["release_ready"] is False
          and history["source_sha256"]=={k:b["source"] for k,b in build["bindings"].items()}
          and history["reports"]=={name:digest(reports/name) for name in group}
          and all(history[key]==build[key] for key in ("elf_sha256","reference","compiler")),
          "mixed accounting evidence mismatch")
    result = dict(compiler=compiler,reference=build["reference"],elf_sha256=expected,elf_bytes=len(image),
                  generated=TAGS,manual=[],review=index,dispatch=dispatch,
                  fixed_abi_machine=machine,scope_count=total,without_fixed_abi_proof=missing,
                  conditional_source=[walk,thin],resolve_transition=resolution,conditional_accounting=history,
                  signed_replays="Separate workflow. No runtime result inferred here.",
                  formal_equivalence=False,release_ready=False,
                  open_obligations=["Full upstream promises for all selectors, including arbitrary layouts",
                                    "External calls, runtime rollback and compute constraints",
                                    "Reachability, Headline, Never, Exit and the two-call NoFreeRide history"])
    (certs/"current-evidence.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Generated 24/24, zero manual handlers. ELF",len(image),"bytes",expected)
    print("OnlyListed covers empty input and 232 unknown bytes.")
    print(total,"fixed ABI scopes from PC zero across",len(machine),"selectors",sorted(machine))
    print("No fixed ABI proof in this run for",missing)
    print(history["theorem"], "under local hypotheses for initialization and 23 successors.")
    print("Open obligations:",*result["open_obligations"],sep="\n  ")


if __name__=="__main__":
    main(Path(sys.argv[1]))
