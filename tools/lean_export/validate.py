"""Validate a machine-readable kernel DAG exported by Lean, not Lean text.

The result enumerates source dependencies and normalized expression roots.
It is not a translation to Rootbit or a semantic proof of its executable.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

LINKS = {
    "bvar": (), "sort": (), "const": (), "nat": (), "string": (),
    "app": ("fn","arg"), "lam": ("type","body"), "forall": ("type","body"),
    "let": ("type","value","body"), "metadata": ("body",), "proj": ("body",),
    "verifiedBody": ("type","body","spec"),
}


def check_graph(path, expected):
    raw = path.read_bytes()
    graph = json.loads(raw)
    assert graph["schema"] == 1
    nodes = graph["nodes"]
    declarations = {x["name"]: x for x in graph["declarations"]}
    assert len(declarations) == len(graph["declarations"])
    assert len(graph["rows"]) == len(expected)
    assert {row["selector"] for row in graph["rows"]} == expected
    references = set()
    for i, item in enumerate(nodes):
        kind = item["kind"]
        assert kind in LINKS, ("unsupported or open expression",kind)
        for key in LINKS[kind]:
            assert type(item[key]) is int and 0 <= item[key] < i, "invalid term edge"
        if kind == "const":
            references.add(item["name"])
        if kind == "verifiedBody":
            assert item["proofOmitted"] is True
    domain = {name for name in references if name.startswith(graph["domainPrefix"])}
    assert set(declarations) == domain
    def root(i):
        assert type(i) is int and 0 <= i < len(nodes)
    for d in declarations.values():
        root(d["type"])
        if d["body"] is not None:
            root(d["body"])
    root(graph["type"])
    root(graph["body"])

    def walk(index):
        seen, todo, anchors, deps = set(), [index], set(), set()
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            item = nodes[i]
            kind = item["kind"]
            if kind == "verifiedBody":
                anchors.add(i)
            if kind == "const":
                name = item["name"]
                deps.add(name)
                decl = declarations.get(name)
                if decl and decl["body"] is not None:
                    todo.append(decl["body"])
            todo.extend(item[key] for key in LINKS[kind])
        return seen, anchors, deps

    rows = []
    for row in graph["rows"]:
        root(row["tagTerm"])
        root(row["entry"])
        assert nodes[row["entry"]]["kind"] == "const", "entry is not a named declaration"
        name = nodes[row["entry"]]["name"]
        assert declarations[name]["body"] is not None
        seen, anchors, deps = walk(row["entry"])
        rows.append(dict(selector=row["selector"], entry=name, reachable_nodes=len(seen),
                         normalized_anchors=len(anchors),
                         external_constants=len(deps-set(declarations)),
                         automatically_lowered_from_dag=False, elf_certified=False))
    return dict(schema=1,sha256=sha256(raw).hexdigest(),dispatcher=graph["dispatcher"],
                node_count=len(nodes),domain_declarations=len(declarations),
                unresolved_external_constants=len(references-domain),rows=rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--fixture-only",action="store_true")
    args = p.parse_args()
    fixture = check_graph(args.directory/"fixture-kernel.json",{7,19})
    assert fixture["domain_declarations"] >= 3
    if args.fixture_only:
        print("Named independent two-row fixture passed")
        return
    core = check_graph(args.directory/"core-kernel.json",{0,2,*range(4,18),19,*range(21,27)})
    names = {r["selector"]:r for r in core["rows"]}
    assert names[14]["normalized_anchors"] > 0 and names[22]["normalized_anchors"] > 0
    result = dict(scope=__doc__,core=core,fixture=fixture)
    (args.directory/"kernel-inventory.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"Lean kernel evidence: {len(core['rows'])} selectors, {core['node_count']} DAG nodes, "
          f"{core['domain_declarations']} domain declarations")
    print("Named independent two-row fixture passed")
    print("This export does not claim executable lowering or Rootbit machine-code certification.")


if __name__ == "__main__":
    main()
