"""Measure explicit CU boundaries against Rust, or replay the pinned probes offline."""
import argparse
from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from budget_compat import MAXIMUM, Plan, assess, compare_limits
from check_frozen import FIXTURES, ORIGINAL, build, edge_inputs, expected_accounts, fingerprint, load_tests
from check_positions import IMAGE
from solders.compute_budget import set_compute_unit_limit
from solders.instruction import CompiledInstruction
from transfer_vm import Account, Transaction, program, resolved, run

RECORD = HERE / "cu_bounds.json"
DEFAULT = 200_000
LIMITS = {"span-109": None, "span-139": None, "span-949": MAXIMUM, "span-1179": MAXIMUM}


def application(wire, limit):
    tx = Transaction.from_bytes(wire)
    tx.verify()
    keys, ops = tx.message.account_keys, tx.message.instructions
    assert len(ops) == 1 + int(limit is not None)
    if limit is not None:
        budget = set_compute_unit_limit(limit)
        assert keys[ops[0].program_id_index] == budget.program_id
        assert not ops[0].accounts and ops[0].data == budget.data
    call = ops[-1]
    assert keys[call.program_id_index] == program
    return keys[:len(tx.signatures)], tuple(keys[i] for i in call.accounts), call.data


def frozen_receipt(row, limit, state, tag, candidate):
    # Wire, fee, snapshot, outcome, inner calls and all account bytes must
    # hash back to the independent live receipt before accepting this replay.
    budget, units, error, calls, _ = row
    assert budget == limit
    _, wire, fee = candidate[2]
    inner = [CompiledInstruction.from_bytes(bytes.fromhex(ix)) for ix in calls]
    after = state if error else expected_accounts(state, tag, 7)
    return after, error, (inner, wire, fee), units


def measure(candidate, original, name, tag, state, records, frozen):
    samples = {}
    wires = set()
    rows = []
    initial = LIMITS[name]

    def pair(limit):
        if limit in samples:
            return samples[limit]
        key = ("edges", name, tag, 7, limit)
        current = run(candidate, state, tag, 7, limit=limit)
        if original is None:
            ref = frozen_receipt(frozen["probes"][len(rows)], limit, state, tag, current)
        else:
            ref = run(original, state, tag, 7, limit=limit)
        digest, err, units = fingerprint(key, state, "", ref)
        if original is None:
            assert digest == frozen["probes"][len(rows)][4], ("Rust receipt", key)
        if limit == initial:
            assert (digest, units) == records[key], ("original changed", key)
        fingerprint(key, state, "", current)
        rows.append([limit, units, err, [bytes(ix).hex() for ix in ref[2][0]], digest])
        requested = DEFAULT if limit is None else limit
        verdict = assess(ref, current, requested)
        wire, fee = current[2][1:]
        assert wire not in wires
        wires.add(wire)
        call = application(wire, limit)
        baseline = samples[initial][1] if samples else current
        assert call == application(baseline[2][1], initial) and fee == baseline[2][2]
        for receipt, meter in ((ref, verdict.reference_meter), (current, verdict.candidate_meter)):
            if receipt[1] is None:
                assert resolved(receipt) == resolved(baseline)
            else:
                assert receipt[0] == state and meter
        samples[limit] = ref, current, verdict
        return samples[limit]

    ref, current, verdict = pair(initial)
    assert ref[1] and current[1] is None and not verdict.strict and verdict.reference_meter
    if initial == MAXIMUM:
        plan = compare_limits(lambda n: pair(n)[0], lambda n: pair(n)[1],
                              limit=initial, effects=resolved)
        assert plan == Plan("blocked") and len(samples) == 1
        return dict(name=name, tag=tag, action="blocked", probes=rows)

    # Probe both programs at every midpoint. A successful bisection assumes
    # one monotone success interval on these particular fixed-message paths.
    assert pair(MAXIMUM)[2].strict and pair(MAXIMUM)[0][1] is None

    def threshold(side):
        lo, hi = 0, MAXIMUM
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if pair(mid)[side][1] is None:
                hi = mid
            else:
                lo = mid
        assert 1 < hi < MAXIMUM
        below = pair(hi - 1)[side]
        assert below[1] and below[3] == hi - 1 and len(below[2][0]) == 1
        assert resolved(below)[1] == resolved(pair(hi)[side])[1]
        assert pair(hi)[side][3] == pair(hi + 1)[side][3] == hi
        return hi

    rust, rootbit = threshold(0), threshold(1)
    assert rootbit < DEFAULT < rust
    for limit, (a, b, match) in samples.items():
        if limit is None:
            continue
        assert (a[1] is None) == (limit >= rust)
        assert (b[1] is None) == (limit >= rootbit)
        if limit >= rootbit:
            assert match.strict == (limit >= rust)
    return dict(name=name, tag=tag, action="measured", rust=rust, rootbit=rootbit, probes=rows)

def render(cases):
    # One line per probe keeps the reviewed boundaries and exact errors visible.
    lines = ["["]
    for case in cases:
        header = {k: value for k, value in case.items() if k != "probes"}
        lines.append("  " + json.dumps(header)[:-1] + ', "probes": [')
        lines.append(",\n".join("    " + json.dumps(row) for row in case["probes"]))
        lines.append("  ]},")
    lines[-1] = "  ]}"
    return "\n".join(lines) + "\n]\n"


def main():
    if not __debug__:
        raise SystemExit("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path, nargs="?")
    parser.add_argument("--capture", action="store_true", help="print new live observations")
    args = parser.parse_args()
    if args.capture and args.artifacts is None:
        parser.error("capture needs a Rust build")
    load_tests(args.artifacts)
    from check_v16 import original
    if args.artifacts:
        assert sha256(original).hexdigest() == ORIGINAL
    candidate = build(rust_transfers=True, joined=True, dynamic_market=True,
                      multislot=True, positions=True)
    assert sha256(candidate).hexdigest() == IMAGE
    states = json.loads((FIXTURES / "rust-states.json").read_text())
    insured = [Account.from_bytes(zlib.decompress(b64decode(row, validate=True)))
               for row in states["insured"]]
    records = {}
    for line in (FIXTURES / "rust-observations.jsonl").read_text().splitlines():
        *key, digest, units = json.loads(line)
        records[tuple(key)] = digest, units
    frozen = None if args.capture else json.loads(RECORD.read_text())
    if frozen is not None:
        assert sha256(render(frozen).encode()).hexdigest() == (
            "07e2d314e576d356b712319525eecf13c9bb9edfaa3c017ead82524301d035ce")
    actual = []
    for name, tag, initial, state in edge_inputs(insured):
        if name not in LIMITS or initial != LIMITS[name]:
            continue
        expected = None if frozen is None else frozen[len(actual)]
        observed = measure(candidate, original, name, tag, state, records, expected)
        actual.append(observed)
        if not args.capture:
            assert observed == expected, ("probe changed", name, tag)
            print(name, tag, observed["action"], observed.get("rust"), observed.get("rootbit"),
                  len(observed["probes"]), "signed pairs")
    assert len(actual) == 8
    assert {(c["name"], c["tag"]) for c in actual} == {(n, t) for n in LIMITS for t in (3, 4)}
    if args.capture:
        sys.stdout.write(render(actual))
    else:
        assert actual == frozen
        print(sum(len(c["probes"]) for c in actual), "paired observations including 8 original mismatches")


if __name__ == "__main__":
    main()
