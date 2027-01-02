"""Compare complete signed Core transactions and the continuous account ledger.

These are concrete execution witnesses. A matching history gives no proof
that arbitrary histories satisfy the promises in the upstream audit.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_candidate_replay import core, ledger_report, close_probes, Pubkey, Keypair
from current_core import UPSTREAM, CURRENT_COMPILER, CORE_DIGEST, TAGS


def main(folder, reference):
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    lean = reference.read_bytes()
    image = (folder/"program.elf").read_bytes()
    build = json.loads((folder/"build.json").read_bytes())
    assert sha256(lean).hexdigest() == CORE_DIGEST
    assert build["reference"] == UPSTREAM and build["compiler"] == CURRENT_COMPILER
    assert build["complete"] and not build["manual"] and not build["formal_equivalence"]
    assert build["generated"] == TAGS and sha256(image).hexdigest() == build["elf_sha256"]
    steps = []
    receipts, covered = core.economic_path(image, lean, public_exit=True, audit_steps=steps)
    assert sorted(covered) == TAGS and len(receipts) == len(steps) == 87
    ledger = ledger_report(steps, build, CORE_DIGEST)
    (folder/"ledger-history.json").write_text(json.dumps(ledger, indent=2)+"\n", encoding="utf8")
    assert not close_probes(Pubkey.new_unique(), image, lean, Keypair.from_seed(bytes([49])*32))


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
