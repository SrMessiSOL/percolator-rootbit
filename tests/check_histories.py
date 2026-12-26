"""Recheck repeated transfer histories without rewriting either compiler or reference.

Each chain starts at an upstream-created state. Replay the same amounts with
the integrated ELF and an extra post-write portfolio pass. Maintain rollback
checks and stop on the first divergent transition with reproducible coordinates.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from random import Random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("artifacts", type=Path)
parser.add_argument("--validator", type=Path, help="host executable built from validate_post.rs")
args = parser.parse_args()
if not __debug__:
    raise RuntimeError("enable assertions")
from check_v16 import original, run
from check_v16_extended import history
from check_v16_attribution import duplicate_check, ORIGINAL
from check_v16_integrated import build
from check_v16_contract import expected_accounts

candidate = build()
assert sha256(original).hexdigest() == ORIGINAL
assert sha256(candidate).hexdigest() == "fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f"
extra = {tag: duplicate_check(tag) for tag in (3, 4)}


def balance(account, offset, width):
    return int.from_bytes(account.data[offset:offset + width], "little")


def inputs(state, step, rng):
    # Always sample a deposit and a withdrawal with small amounts alongside
    # zero, signed-domain, capital and liquidity boundaries.
    if step % 8 in (0, 1):
        return 3 + step % 8, rng.randint(1, 10000)
    tag = rng.choice([3, 4])
    liquidity = balance(state[2 if tag == 3 else 3], 64, 8)
    capital = balance(state[1], 148, 16)
    edge = rng.choice([liquidity, capital])
    return tag, rng.choice([0, 1, 7, max(edge - 1, 0), edge, edge + 1,
                            rng.getrandbits(31), 2**64 - 1, 2**64, 2**128 - 1])


def check():
    rng = Random(20261226)
    count = accepted = chains = 0
    post = bytearray()
    checked = {3: 0, 4: 0}
    by_tag = {3: 0, 4: 0}
    for capacity in (1, 2, 5):
        for fee in (0, 30):
            for stage, state in history(capacity, trade_fee=fee):
                chains += 1
                for step in range(24):
                    tag, amount = inputs(state, step, rng)
                    case = (capacity, fee, stage, step, tag, amount)
                    upstream, actual, repeated = [
                        run(elf, state, tag, amount) for elf in (original, candidate, extra[tag])
                    ]
                    assert upstream[:3] == actual[:3] == repeated[:3], (
                        case, upstream[1], actual[1], repeated[1])
                    if upstream[1] is None:
                        assert upstream[0] == expected_accounts(state, tag, amount), case
                        accepted += 1
                        by_tag[tag] += 1
                        if amount and args.validator:
                            m, p = (bytes(acc.data) for acc in actual[0][:2])
                            post.extend(struct.pack("<BII", tag, len(m), len(p)) + m + p)
                            checked[tag] += 1
                    else:
                        assert upstream[0] == state, case
                    state = upstream[0]
                    count += 1
    print("histories", chains, "transitions", count, "commits", accepted,
          "by tag", by_tag, "rollbacks", count - accepted)
    assert (chains, count, by_tag) == (50, 1200, {3: 272, 4: 131})
    if args.validator:
        result = subprocess.run([str(args.validator.resolve())], input=post,
                                stdout=subprocess.PIPE, check=True)
        line = result.stdout.decode().strip()
        assert line == f"upstream validated deposit={checked[3]} withdraw={checked[4]}"
        print(line)
    else:
        print("host post-state validation skipped (pass --validator)")


if __name__ == "__main__":
    check()
