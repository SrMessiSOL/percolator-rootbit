"""Check every standalone V16 source that emits a dynamic write."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from toolchain import use_rootbit
use_rootbit()

from rb import ir
from rb.compiler import compile_program
from rb.project import source
from tools.check_writes import check_writes


# Review changes to the number of physical sites even if both builds agree.
EXPECTED = {
    "init_market_dynamic_v16": (26, 1),
    "ledger_sync_v16": (0, 1),
    "ledger_topup_v16": (0, 1),
    "multislot_trade_v16": (14, 0),
    "position_trade_v16": (18, 0),
}


def main():
    found = {}
    for path in sorted((HERE.parent / "src").glob("*.root")):
        text = source(path)
        blob = ir.encode(text)
        if not ir.header(blob)[1] & (ir.ZERO_TAIL | ir.TAIL_STORE):
            continue
        for optimized in (False, True):
            report = check_writes(text, optimize=optimized)
            image, _ = compile_program(blob, optimize=optimized)
            if sha256(image).hexdigest() != report["elf_sha256"]:
                raise ValueError(f"tracing changed {path.name}")
            kinds = Counter(site["kind"] for site in report["sites"])
            counts = (kinds["word"], kinds["clear"])
            if counts != EXPECTED.get(path.stem):
                raise ValueError(f"review write sites for {path.name} {kinds}")
            found[path.stem] = counts
            print(path.name, "optimized" if optimized else "plain", counts, report["elf_sha256"])
    if found != EXPECTED:
        raise ValueError(f"incomplete write inventory {found}")


if __name__ == "__main__":
    main()
