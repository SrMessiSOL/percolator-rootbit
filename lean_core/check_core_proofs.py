"""Elaborate model proofs independently and enforce Core's axiom set."""
from pathlib import Path
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def inspect(module, output):
    expected = re.findall(r"^#print axioms (Rootbit\.[\w.]+)$", module.read_text(encoding="utf8"), re.M)
    if not expected or len(set(expected)) != len(expected):
        raise ValueError("missing or repeated theorem in " + str(module))
    for name in expected:
        match = re.search(r"'" + re.escape(name) + r"' (?:does not depend on any axioms|"
                          r"depends on axioms:\s*\[([^\]]*)\])", output)
        if not match:
            raise ValueError("no axiom report for " + name)
        deps = {s.strip() for s in (match[1] or "").split(",") if s.strip()}
        if deps - ALLOWED:
            raise ValueError(f"{name} uses extra axioms: {deps-ALLOWED}")


def main(log, *modules):
    failed = []
    with log.open("w", encoding="utf8") as file:
        for module in modules:
            result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(module)],
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            file.write(result.stdout)
            print(result.stdout, flush=True)
            if result.returncode:
                failed.append(module.name)
                continue
            try:
                inspect(module, result.stdout)
            except ValueError as e:
                failed.append(str(e))
    if failed:
        raise SystemExit("Core proof check failed: " + ", ".join(failed))


if __name__ == "__main__":
    main(*map(Path,sys.argv[1:]))
