"""Reify the generated selector 14 checks and record writes for Lean.

This reader accepts a single straight-line Rootbit fragment. It supplies
the operands and byte offsets to WindDown.lean, without interpreting the
compiler, loader, transaction runtime or machine code.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from current_core import CURRENT_COMPILER, ROOTBIT_DIGEST, UPSTREAM
from port_cli import WIDTH, require

SOURCE = "start_wind_down.root"
HANDLER = "Percolator/Core/Impl/StartWindDown.lean"

# One complete parse, including the rejection codes and event even though
# the audit states the success predicate and record update without these.
FRAGMENT = re.compile(
    r"""program start_wind_down
checked integers
input tag:u8
account market mut owned (?P<fields>magic:u32 status:u8 rules:opaque259 max_age:u64 pricing:opaque16 last_slot:u64 rest:opaque160 wind_down_slot:u64 reserve:opaque8)
require tag == (?P<tag>14) else 30
require market\.lamports != (?P<empty>0) else 31
require market\.magic == (?P<marker>1347701581) else 100
require market\.status == (?P<active>0) else 101
let now:u64 = clock_slot\(\)
require market\.last_slot <= now else 105
require market\.max_age < now - market\.last_slot else 105
market\.status = (?P<next>1)
market\.wind_down_slot = now
log64\((?P=tag), now, market\.last_slot, 0, 0\)
accept
""")


def reify(raw):
    match = FRAGMENT.fullmatch(raw.decode("ascii"))
    require(match is not None, "unreviewed selector 14 source")
    operands = match.groupdict()
    size = 0
    for field in operands.pop("fields").split():
        name, kind = field.split(":")
        operands[name] = str(size)
        size += int(kind[6:]) if kind.startswith("opaque") else WIDTH[kind]
    operands["size"] = str(size)
    operands["sha256"] = sha256(raw).hexdigest()
    template = (HERE/"WindDown.lean.in").read_text(encoding="utf8")
    return re.sub(r"@(\w+)@", lambda m: operands[m[1]], template)


def main(project):
    inventory = json.loads((project/"inventory.json").read_bytes())
    build = json.loads((project/"build.json").read_bytes())
    upstream = json.loads((project/"upstream.json").read_bytes())
    require(upstream["reference"] == build["reference"] == UPSTREAM
            and build["compiler"] == CURRENT_COMPILER
            and inventory["complete"] and not inventory["missing"]
            and build["complete"] and not build["manual"] and 14 in build["generated"]
            and sha256((project/"program.elf").read_bytes()).hexdigest()
            == build["elf_sha256"] == ROOTBIT_DIGEST, "expected the reviewed current project")
    row = inventory["selectors"]["14"]
    raw = (project/SOURCE).read_bytes()
    require(row["generated"] and not row["linked_only"] and row["output"] == SOURCE
            and row["operation"] == "IxOp.startWindDown"
            and row["entry"] == "StartWindDown.windDownEntry"
            and row["handler_sha256"] == upstream["files"][HANDLER]["normalized"]
            and sha256(raw).hexdigest() == row["source_sha256"] == build["bindings"]["14"]["source"],
            "selector 14 source binding")
    (project/"WindDown.lean").write_text(reify(raw), encoding="utf8")
    print("Reified selector 14 guards and market update", row["source_sha256"])


if __name__ == "__main__":
    require(len(sys.argv) == 2, "usage: reify_clock.py PROJECT")
    main(Path(sys.argv[1]).resolve())
