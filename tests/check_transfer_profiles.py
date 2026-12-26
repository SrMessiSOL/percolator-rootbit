"""Exercise the two transfer policies on additional synthetic boundaries."""

import argparse
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
GUARDED = "fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f"
RUST_RULES = "3b80266ad0a3376f8b2129023a701fbe52393a98983b934123889281d513a522"


def cases(states):
    from check_v16_contract import edit

    state = states["insured"]
    # The alternate ID is nonzero. The second ID differs only at its last byte.
    group = int.from_bytes(bytes(range(32)), "little")
    market = edit(state, 0, (464, 32, group))
    same = edit(market, 1, (16, 32, group))
    different = edit(market, 1, (16, 32, group ^ (1 << 255)))
    for tag, amount in ((3, 0), (3, 11), (4, 11)):
        yield "same", same, tag, amount, None, 16
        yield "different", different, tag, amount, 16, 16
    yield "zero", different, 4, 0, None, None
    yield "identity", edit(same, 1, (48, 32, group)), 3, 11, 16, 16

    total = int.from_bytes(state[0].data[781:797], "little")
    for adjustment in (-1, 0, 1):
        changed = edit(state, 1, (148, 16, total + adjustment))
        for tag in (3, 4):
            yield f"capital{adjustment}", changed, tag, 11, None, 13 if adjustment > 0 else None

    # Separate loss settlement from withdrawal. Check both sides of each
    # subtraction, including a loss greater than the individual balance.
    for capital, loss, aggregate, status in (
        (40, 0, 10, 25), (40, 0, 11, None), (40, 0, 12, None),
        (40, 5, 4, 25), (40, 5, 5, 25), (40, 5, 15, 25),
        (40, 5, 16, None), (40, 5, 17, None),
        (3, 5, 2, 25), (3, 5, 3, 21), (3, 5, 4, 21),
    ):
        market = edit(state, 0, (781, 16, aggregate), (973, 8, int(loss > 0)))
        changed = edit(market, 1, (148, 16, capital), (164, 16, -loss))
        yield (f"debit-{capital}-{loss}-{aggregate}", changed, 4, 11,
               status, 13 if capital > aggregate else status)

    # Use the pre-insurance state so an unrelated reserve cannot reject the
    # withdrawal. Token custody remains funded. Vary the engine counter only.
    for vault in (10, 11, 12):
        market = edit(states["two_funded"], 0, (749, 16, vault), (781, 16, 11))
        changed = edit(market, 1, (148, 16, 11))
        yield (f"vault-{vault}", changed, 4, 11,
               25 if vault < 11 else None, 11 if vault < 11 else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("assertions required")
    from check_v16 import original, run
    from check_v16_contract import ORIGINAL, expected_accounts
    from check_v16_extended import history

    def read(digest):
        elf = args.artifacts / ("integrated-" + digest[:12]) / "percolator_rootbit.so"
        data = elf.read_bytes()
        assert sha256(data).hexdigest() == digest, elf
        return data

    assert sha256(original).hexdigest() == ORIGINAL
    guarded, diagnostic = read(GUARDED), read(RUST_RULES)
    seen = set()
    differences = 0
    for capacity in (1, 2, 5):
        states = dict(history(capacity))
        for name, before, tag, amount, expected, strict in cases(states):
            key = (capacity, name, tag, amount)
            assert key not in seen
            seen.add(key)
            ref, trial, default = (run(elf, before, tag, amount)
                                   for elf in (original, diagnostic, guarded))
            assert ref[:3] == trial[:3], (key, ref[1], trial[1])
            assert ref[2][1:] == default[2][1:], key
            assert (ref[:3] == default[:3]) == (expected == strict), key
            differences += int(ref[:3] != default[:3])
            for result, code in ((ref, expected), (default, strict)):
                if code is None:
                    assert result[1] is None, (key, result[1])
                    assert result[0] == expected_accounts(before, tag, amount), key
                else:
                    assert f"InstructionErrorCustom({code})" in (result[1] or ""), (key, result[1])
                    assert result[0] == before and not result[2][0], key
    assert len(seen) == 84 and differences == 45
    print(len(seen), "profile controls passed,", differences, "guarded differences")


if __name__ == "__main__":
    main()
