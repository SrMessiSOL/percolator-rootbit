"""Run the actual Lean-evaluated cases and independent universal promises."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from struct import pack,unpack
import sys

MAX = (1<<64)-1
PIN = "449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"
EXPECTED = {
    7: "(x + 1) % (18446744073709551615 + 1)",
    19: "x - 7 if x >= 7 else 18446744073709551615 - (7 - x) + 1",
    35: "x // 3",
    41: "0",
    44: "x",
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("compiler",type=Path)
    args = p.parse_args()
    port = Path(__file__).resolve().parents[1]
    compiler = args.compiler.resolve()
    commit = subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()
    assert commit == PIN
    sys.path[:0] = [str(compiler),str(compiler/"tests"),str(port/"tools"),str(port/"tools/lean_export")]
    from rb.checks.promises import certify
    from test_compact_families import execute
    from kernel_word import lower
    from validate import check_graph
    import rb
    assert compiler in Path(rb.__file__).resolve().parents
    graph_path = args.directory/"word-kernel.json"
    inventory = check_graph(graph_path,set(EXPECTED))
    graph = json.loads(graph_path.read_text())
    observations = json.loads((args.directory/"word-oracle.json").read_text())
    assert len(observations) == 8*len(EXPECTED)
    seen = set()
    for r in observations:
        case = r["selector"],r["input"]
        assert case not in seen and r["selector"] in EXPECTED
        seen.add(case)
    report = []
    for tag, expr in EXPECTED.items():
        source = args.directory/f"word-{tag}.root"
        subprocess.run([sys.executable,"-I",str(port/"tools/port_cli.py"),"kernel-word",
                        str(graph_path),"--selector",str(tag),"-o",str(source)],check=True)
        assert source.read_text() == lower(graph,tag)
        rule = args.directory/f"word-{tag}.promise"
        rule.write_text(f"source {source.name}\ninput x:u64\naccount state signer mut owned result:u64\n"
                        f"allow x <= {MAX}\nset state.result = {expr}\n")
        elf, proof = certify(rule)
        assert proof["claims"] == dict(OnlyIf="proved",Works="proved",Effect="proved"), proof
        assert sha256(elf).hexdigest() == proof["elf_sha256"]
        output = args.directory/f"word-{tag}.elf"
        output.write_bytes(elf)
        assert certify(rule,against=output)[1]["claims"] == proof["claims"]
        cases = [r for r in observations if r["selector"] == tag]
        assert len(cases) == 8
        for r in cases:
            got,_ = execute(elf,pack("<Q",r["input"]),pack("<Q",23))
            assert got[0] is None and unpack("<Q",got[1])[0] == r["output"], (tag,r,got[0])
        report.append(dict(selector=tag,cases=len(cases),proof=proof,source_sha256=sha256(source.read_bytes()).hexdigest()))
    # An unresolved helper must not silently become an identity or a stub.
    bad = json.loads(graph_path.read_text())
    entry = next(r["entry"] for r in bad["rows"] if r["selector"] == 7)
    name = bad["nodes"][entry]["name"]
    next(d for d in bad["declarations"] if d["name"] == name)["body"] = None
    try:
        lower(bad,7)
    except ValueError:
        pass
    else:
        raise AssertionError("opaque entry was lowered")
    # Independent wrong semantic promise: prove the verifier detects it.
    wrong = args.directory/"wrong.promise"
    wrong.write_text(f"source word-7.root\ninput x:u64\naccount state signer mut owned result:u64\n"
                     f"allow x <= {MAX}\nkeep state.result\n")
    assert certify(wrong)[1]["claims"]["Effect"] == "refuted"
    result = dict(compiler=commit,graph_sha256=inventory["sha256"],synthetic_entries=len(report),
                  lean_vm_cases=len(observations),entries=report,percolator_handlers_lowered=0)
    (args.directory/"word-report.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"Elaborated pure UInt64 entries: {len(report)}; Lean/LiteSVM cases: {len(observations)}")
    for r in report:
        print(r["selector"],r["proof"]["elf_sha256"],r["proof"]["claims"])
    print("Unsupported entry and independent wrong effect rejected. No Core lowering claimed.")


if __name__ == "__main__":
    main()
