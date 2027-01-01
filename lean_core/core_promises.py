"""Enumerate the upstream Core audit targets with the pinned Lean predicates.

This is a specification inventory. It neither checks the upstream proof
modules nor grants any Rootbit proof credit. In particular, conjunctions and
their named parts are separate audit entries, not independent proof counts.
"""
from collections import Counter, defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"tools"))
from port_cli import require
from port_project import rows


REFERENCE = "be20f92b596b5ed8779714cc9aa4f4eb62838234"
SVM = "7f545795dafe1424c436162726da5c09634775c0"
CORE = "Percolator.Core.Audit."
KEEPERS = "Percolator.Audit.Keepers"
CHECKS = "Percolator.Audit.ChecksInside"
CORE_KEEPERS = {"PaidMeansSameResult", "OrderExample", "OnePriceInASlot"}
MIXED_KEEPERS = {"NobodyIsNamed", "OnlyTheirAccounts", "Promises"}


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def between(source, start, stop):
    require(source.count(start) == source.count(stop) == 1, f"ambiguous {start}")
    section = source[source.index(start):source.index(stop)]
    require(section, f"missing {start}")
    return section


def checkout(root):
    require(git(root, "rev-parse", "HEAD") == REFERENCE, "unexpected upstream revision")
    files = ["Percolator", "Percolator.lean", "scripts", "lean-toolchain", "lakefile.toml",
             "lake-manifest.json", "AUDIT.md"]
    require(not git(root, "status", "--porcelain", "--", *files), "modified reference inputs")
    subprocess.run([sys.executable, "-IB", "scripts/check_orphans.py"], cwd=root, check=True)
    # AxiomAudit tests *components*, including Governance/Proofs/Audit.lean.
    modules = {}
    for filename in git(root, "ls-tree", "-r", "--name-only", "HEAD", "--", "Percolator").splitlines():
        path = Path(filename)
        if path.suffix == ".lean" and "Audit" in path.with_suffix("").parts:
            name = ".".join(path.with_suffix("").parts)
            require(name not in modules, name)
            modules[name] = dict(path=filename, sha256=digest(root/path))
    require(len(modules) == 92 and sum(k.startswith(CORE) for k in modules) == 29,
            "unexpected audit module set")
    return modules


def extractor(audit, modules):
    # Reuse Toly's declaration selection, offered predicates and used-constant
    # pass verbatim. Stop before the theorem search. Nothing in the actual
    # upstream AxiomAudit.lean or its proof checks is modified.
    declarations = between(audit, "def declarations (", "/-- Adds to `found` every axiom")
    sentences = between(audit, "def offered :", "/-- Adds the sentences")
    parameters = between(audit, "#eval show MetaM Unit from do", "  let count := open_.size")
    imports = "".join(f"import {module}\n" for module in sorted(modules))
    return imports + "\nopen Lean Meta\n\n" + declarations + sentences + parameters + r"""
  let some file ← IO.getEnv "CORE_TARGETS_FILE" | throwError "missing export path"
  let mut out : Array String := #[]
  for module in env.header.moduleNames do
    if module.getRoot == `Percolator && module.components.contains `Audit then
      out := out.push s!"page\t{module}"
  for (module, name) in declarations env do
    let some info := env.find? name | continue
    if isSentence module info then
      out := out.push s!"sentence\t{module}\t{name}"
  for (module, name) in open_ do
    out := out.push s!"parameterized\t{module}\t{name}"
  for op in Percolator.Core.Audit.Program.opcodes do
    out := out.push s!"opcode\t{op.toNat}"
  IO.FS.writeFile file (String.intercalate "\n" out.toList ++ "\n")
"""


def enumerate_targets(root, modules):
    script = extractor((root/"scripts/AxiomAudit.lean").read_text(encoding="utf8"), modules)
    subprocess.run(["lake", "build", "--wfail", *("+"+m for m in sorted(modules))],
                   cwd=root, check=True)
    require(git(root/".lake/packages/lean-svm", "rev-parse", "HEAD") == SVM, "wrong lean-svm")
    with tempfile.TemporaryDirectory() as scratch:
        code, output = Path(scratch)/"CoreTargets.lean", Path(scratch)/"targets.tsv"
        code.write_text(script, encoding="utf8")
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(code)], cwd=root,
                       env={**os.environ, "CORE_TARGETS_FILE": str(output)}, check=True)
        records = output.read_text(encoding="utf8").splitlines()
    pages, targets, opcodes = [], {}, []
    for line in records:
        kind, *rest = line.split("\t")
        if kind == "page":
            module, = rest
            pages.append(module)
        elif kind == "opcode":
            tag, = rest
            opcodes.append(int(tag))
        else:
            module, name = rest
            require(kind in ("sentence", "parameterized") and name and name not in targets
                    and module in modules, line)
            targets[name] = dict(module=module, kind=kind)
    require(sorted(pages) == sorted(modules), "missing or unexpected elaborated audit module")
    return targets, opcodes, sha256(script.encode()).hexdigest()


def index_routes(root, opcodes):
    program = (root/"Percolator/Core/Program.lean").read_text(encoding="utf8")
    layout = (root/"Percolator/Layout.lean").read_text(encoding="utf8")
    table = rows(program, layout)
    require(len(table) == 24 and list(table) == opcodes, "dispatcher differs from Program.opcodes")
    guide = between((root/"AUDIT.md").read_text(encoding="utf8"), "<!-- guide -->", "<!-- end guide -->")
    routing, pages = {}, defaultdict(list)
    for line in guide.splitlines():
        if match := re.match(r"^\| (\d+(?:, \d+)*) ", line):
            tags = list(map(int, match[1].split(", ")))
            docs = re.findall(r"\(Percolator/Core/Audit/(\w+)\.lean\)", line)
            require(docs and (len(docs) == 1 or len(docs) == len(tags)), line)
            for i, tag in enumerate(tags):
                require(tag not in routing and tag in table, line)
                module = CORE + docs[0 if len(docs) == 1 else i]
                pages[module].append(tag)
                routing[tag] = dict(operation=table[tag]["operation"], entry=table[tag]["entry"],
                                    audit_module=module)
    require(routing.keys() == table.keys(), "AUDIT guide and Core rows differ")
    return routing, pages


def classify(module, name, pages):
    """Group by defining page. Selector lists are page links, not proof claims."""
    leaf = name.rsplit(".", 1)[-1]
    if module == CHECKS and name == "Percolator.CoreChecksInside":
        return "checks_inside", []
    if module == KEEPERS:
        if leaf in CORE_KEEPERS:
            return "keepers", [4] if leaf == "OnePriceInASlot" else [10]
        require(leaf in MIXED_KEEPERS, f"unclassified keeper promise {name}")
        return "cross_program", []
    if not module.startswith(CORE):
        return None
    page = module[len(CORE):]
    if page == "Program":
        return "dispatch", []
    if page in ("Headline", "Never", "NoRug", "Exit") or leaf == "NoFreeRide":
        return "histories", []
    if module in pages:
        return "operations", sorted(pages[module])
    return "shared_core", []


def main(root, output):
    modules = checkout(root)
    targets, opcodes, tool = enumerate_targets(root, modules)
    routes, pages = index_routes(root, opcodes)
    core, context = {}, {}
    for name, entry in sorted(targets.items()):
        group = classify(entry["module"], name, pages)
        if group is None:
            continue
        section, tags = group
        dest = context if section == "cross_program" else core
        dest[name] = dict(**entry, group=section, page_selectors=tags)
    require({t["module"] for t in core.values()} >= set(pages), "missing operation audit targets")
    require({n.rsplit(".", 1)[-1] for n in core if n.startswith(KEEPERS+".")} == CORE_KEEPERS
            and {n.rsplit(".", 1)[-1] for n in context} == MIXED_KEEPERS, "keeper scope mismatch")
    for n in ("Percolator.CoreChecksInside", CORE+"Program.OnlyListed", CORE+"Headline.StaysSane",
              CORE+"Never.RecordsFollowTheVault", CORE+"Exit.EverybodyLeavesTheDex",
              CORE+"Exit.AlwaysCanClose",
              CORE+"NoRugText.NoRug", CORE+"CloseThinText.NoFreeRide"):
        require(n in core, f"missing {n}")
    require(not git(root, "status", "--porcelain", "--", "Percolator", "scripts", "AUDIT.md"),
            "reference changed during enumeration")
    # Links are checked against elaborated Lean names. A link means a
    # contract observes part of a proposition, even when other parts of
    # that proposition (including reachability) remain unproved.
    links = json.loads(Path(__file__).with_name("contract_targets.json").read_bytes())
    for entry in core.values():
        entry["related_rootbit_contracts"] = []
    for file, labels in links.items():
        require(Path(file).name == file and file.endswith(".root") and labels and
                Path(__file__).with_name(file).is_file() and len(labels)==len(set(labels)),
                "invalid Rootbit contract link "+file)
        for label in labels:
            name = label if label.startswith("Percolator.") else CORE+label
            require(name in core, "outside the Core audit: "+name)
            core[name]["related_rootbit_contracts"].append(file)
    # Record the actual named conjuncts in this revision, without
    # inheriting direct links or treating a dependency as a proof.
    pages_by_namespace = {"Withdraw":"WithdrawCollateral","TakeoverText":"Takeover",
                          "NoRugText":"NoRug"}
    bundles = set()
    for ns in ("InitDex","CreateMarket","PayIn","PotPayout","Withdraw","TradeOp11",
               "TradeOp23","TakeoverText","NoRugText"):
        page = pages_by_namespace.get(ns,ns)
        title = "NoRug" if ns=="NoRugText" else "Promises"
        name = CORE+ns+"."+title
        source = (root/"Percolator"/"Core"/"Audit"/(page+".lean")).read_text(encoding="utf8")
        start = "def "+title+" : Prop :="
        require(name in core and source.count(start)==1, "unexpected bundle "+name)
        body = source.split(start,1)[1].split("\n\n",1)[0]
        components = []
        for ref in map(str.strip,body.split("∧")):
            if ref.startswith(CORE):
                part = ref
            else:
                owner = "TradeText" if ref=="CreditIsThere" else ns
                part = CORE+owner+"."+ref
            require(part in core and core[part]["related_rootbit_contracts"],
                    "missing component link "+part)
            components.append(part)
        require(len(components)==len(set(components))>1,"invalid bundle "+name)
        core[name]["components"] = components
        bundles.add(name)
    unlinked = {k for k,t in core.items() if not t["related_rootbit_contracts"]}
    require(unlinked==bundles,"unexpected audit link status "+str(unlinked ^ bundles))
    print("Core conjunctions indexed", len(bundles), "without proof credit")
    print("Core contract cross-references",len(links),"files,",
          sum(bool(t["related_rootbit_contracts"]) for t in core.values()),"related audit entries")
    inputs = {path:digest(root/path) for path in ("scripts/AxiomAudit.lean", "scripts/check-kernel.sh",
              "AUDIT.md", "Percolator/Core/Program.lean", "Percolator/Layout.lean")}
    report = dict(reference=REFERENCE, lean_svm=SVM, inputs=inputs, extractor_sha256=tool,
                  audit_modules=modules, selectors=sorted(routes), routes=routes, targets=core,
                  counts=dict(total=len(core), by_group=Counter(t["group"] for t in core.values()),
                              by_kind=Counter(t["kind"] for t in core.values())),
                  cross_program_context=context, upstream_proofs_checked=False,
                  rootbit_proofs_checked=False, formal_equivalence=False,
                  scope="Upstream specification only. Counts include aggregate propositions and witnesses. "
                        "Related contracts are partial projections. Cross-program conjunctions are separate.")
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("x", encoding="utf8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False, sort_keys=True)
        f.write("\n")
    print("Core specification inventory", json.dumps(report["counts"], sort_keys=True))
    print("No proof credit. Audit modules", len(modules), "cross-program conjunctions", len(context))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("expected pinned Lean checkout and new report path")
    main(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve())
