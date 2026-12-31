"""Read the two fixed portfolio operations from the current generated project.

The reviewed programs define the complete shape, including zero_tail,
the matcher assignment, alias roles, signer flags, clock and event.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from port_cli import WIDTH, require

OPS = {
    "5": ("new_portfolio.root", "IxOp.initPortfolio", "NewPortfolio.initEntry"),
    "22": ("set_matcher.root", "IxOp.setPortfolioMatcher", "SetMatcher.setMatcherEntry"),
}


def decode(project, tag, build, inventory, upstream):
    name, op, entry = OPS[tag]
    row = inventory["selectors"][tag]
    data = (project/name).read_bytes()
    handler = "Percolator/Core/Impl/" + entry.split(".")[0] + ".lean"
    digest = sha256(data).hexdigest()
    require(row["generated"] and not row["linked_only"] and row["operation"] == op
            and row["entry"] == entry and row["output"] == name
            and row["handler_sha256"] == upstream["files"][handler]["normalized"]
            and row["source_sha256"] == build["bindings"][tag]["source"] == digest,
            "unexpected portfolio binding " + str(row))
    text = data.decode("ascii")
    reviewed = (HERE/name).read_text(encoding="ascii")
    require(text in (reviewed, reviewed.replace("reserved", "bankrupt")),
            "unreviewed portfolio operation: " + text)
    lines = text.splitlines()
    result = {"digest"+tag: digest}
    def layout(line, prefix):
        offset = 0
        for field in line.split("magic:", 1)[1].split()[1:]:
            key, kind = field.split(":")
            result[prefix+key] = str(4+offset)
            offset += int(kind[6:]) if kind.startswith("opaque") else WIDTH[kind]
        result[prefix+"size"] = str(4+offset)

    if tag == "5":
        layout(lines[3], "dex")
        layout(lines[4], "init")
        result.update(initLen=lines[10].split()[3], initMagic=lines[12].split()[2],
                      dexMagic=lines[8].split()[3], initTag=lines[6].split()[3])
    else:
        layout(lines[3], "edit")
        result.update(editMagic=lines[8].split()[3], editTag=lines[6].split()[3])
    print("Reified portfolio", tag, digest)
    return result


def main(project):
    meta = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())
    upstream = json.loads((project/"upstream.json").read_bytes())
    verify_image(meta, (project/"program.elf").read_bytes())
    require(upstream["reference"] == meta["reference"] == UPSTREAM
            and meta["compiler"] == CURRENT_COMPILER and meta["complete"] and not meta["manual"]
            and inventory["complete"] and not inventory["missing"], "incomplete portfolio project")
    values = {}
    for tag in OPS:
        values.update(decode(project, tag, meta, inventory, upstream))
    template = (HERE/"CorePortfolio.lean.in").read_text(encoding="utf8")
    (project/"CorePortfolio.lean").write_text(re.sub(r"@(\w+)@", lambda m: values[m[1]], template), encoding="utf8")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
