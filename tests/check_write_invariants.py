"""Replay every distinct mixed instruction prefix and check the complete write set."""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))


def prefixes(scenarios):
    """Each prefix is its own transaction. Never continue past a failure."""
    seen = {}
    for name, ops, failure in scenarios:
        assert failure is None or failure == len(ops) - 1
        for length in range(1, len(ops) + 1):
            seq = ops[:length]
            error = failure if failure == length - 1 else None
            if seq in seen:
                assert seen[seq] == error
                continue
            seen[seq] = error
            yield name, seq, error


def has_ledger(op):
    # Six minus the ledger executes the five-account form.
    tag, _, arity, *fault = op
    count = arity + (fault == ["extra"]) - (fault == ["missing"])
    return tag == 54 or (tag == 9 and count >= 6)


def check_write(before, after, op):
    """Apply fixture oracles to a single instruction, including untouched accounts."""
    from check_v16_contract import expected_accounts
    from check_v16_insurance import assert_effects
    from check_v16_ledger import expected_ledger
    from check_v16_policy import fields
    from check_v16 import Account

    tag, value, *_ = op
    assert len(before) == len(after) == 5
    if tag in (3, 4):
        assert after[:4] == expected_accounts(before[:4], tag, value)
        assert after[4] == before[4]
    elif tag in (9, 54):
        if tag == 9:
            assert after[1] == before[1]
            assert_effects([before[i] for i in (0, 2, 3)], [after[i] for i in (0, 2, 3)], value)
        else:
            assert after[:4] == before[:4]
        expected = expected_ledger(before[4], before[0].data, value) if has_ledger(op) else before[4]
        assert after[4] == expected
    else:
        assert tag in (37, 38, 49, 58, 59)
        market = before[0]
        data = bytearray(market.data)
        for start, patch in fields(tag, (value, 41) if tag == 38 else (value,)):
            data[start:start + len(patch)] = patch
        assert after[0] == Account(market.lamports, bytes(data), market.owner,
                                   market.executable, market.rent_epoch)
        assert after[1:] == before[1:]


def negative_controls(before, after, op):
    """Perturb actual outputs, including bytes outside the intended writes."""
    from check_v16 import Account

    tag = op[0]
    pos = {3: 749, 4: 781, 9: 2217, 37: 194, 38: 160, 49: 196, 54: 765, 58: 446, 59: 128}
    for index, start in enumerate((pos[tag], 148, 64, 64, 160)):
        account = after[index]
        data = bytearray(account.data)
        data[start] ^= 1
        edited = list(after)
        edited[index] = Account(account.lamports, bytes(data), account.owner,
                                account.executable, account.rent_epoch)
        try:
            check_write(before, edited, op)
        except AssertionError:
            continue
        raise AssertionError(("undetected mutation", op, index, start))
    return 5


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("--candidate", type=Path, help="existing integrated ELF, otherwise compile")
    parser.add_argument("--validator", type=Path, help="host executable built from validate_post.rs")
    args = parser.parse_args()
    import check_v16_integrated as suite
    suite.load_tests(args.artifacts)
    reference = suite.v.original
    assert sha256(reference).hexdigest() == suite.policy.CONTROL
    binary = args.candidate.read_bytes() if args.candidate else suite.build()
    assert binary != reference, "refusing a reference self-comparison"
    print("candidate", sha256(binary).hexdigest(), flush=True)
    commits = Counter()
    rejected = controls = 0
    post = bytearray()
    for n in (1, 2, 5):
        initial = [*dict(suite.extended.history(n))["insured"], suite.ledger.ledger(bytes(176) + b"keep?")]
        states = {(): initial}
        for name, seq, failure in prefixes(suite.cross_scenarios()):
            case = (n, name, len(seq), seq[-1])
            a, b = (suite.transact(elf, initial, seq) for elf in (reference, binary))
            assert a[:-1] == b[:-1], (case, a[1], b[1])
            assert len(b[0]) <= 1232
            if failure is not None:
                assert "((" + str(failure) + "," in b[1] and b[2] == initial, case
                rejected += 1
                continue
            assert not b[1], (case, b[1])
            before, after = states[seq[:-1]], b[2]
            try:
                check_write(before, after, seq[-1])
            except AssertionError as exc:
                raise AssertionError(("write invariant", case)) from exc
            controls += negative_controls(before, after, seq[-1])
            states[seq] = after
            tag = seq[-1][0]
            commits[tag, has_ledger(seq[-1])] += 1
            if args.validator:
                market, portfolio = (bytes(acc.data) for acc in after[:2])
                post.extend(struct.pack("<BII", tag, len(market), len(portfolio)) + market + portfolio)
    print("commits", sum(commits.values()), dict(sorted(commits.items())),
          "rollbacks", rejected, "mutations detected", controls)
    expected = {(tag, tag == 54 or (tag == 9 and arity == 6)): 15 for tag, _, arity in suite.FULL}
    assert len(expected) == 10 and commits == expected
    assert (rejected, controls) == (138, 750)
    if args.validator:
        result = subprocess.run([str(args.validator.resolve()), "--prefixes"], input=post,
                                stdout=subprocess.PIPE, check=True)
        line = result.stdout.decode().strip()
        assert line == f"upstream validated prefixes={sum(commits.values())}"
        print(line)
    else:
        print("upstream host predicates skipped (pass --validator)")


if __name__ == "__main__":
    main()
