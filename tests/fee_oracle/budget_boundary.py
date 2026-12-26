"""Replay signed setup instructions and measure the shared execution boundary."""
import csv
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_v16 import build, original, run, number, mutate, out
from check_v16_extended import history
from fee_oracle.edge_replay import CASES, ORIGINAL

MAX = 1_400_000


def first_success(execute):
    outcome = execute(MAX)
    if outcome[1] is not None:
        assert outcome[3] == MAX and "FailedToComplete" in outcome[1]
        return None
    low, high = 0, MAX
    measured = outcome[3]
    if 1 < measured <= high and execute(measured)[1] is None:
        high = measured
        if execute(measured - 1)[1] is not None:
            low = measured - 1
    while high - low > 1:
        mid = (low + high) // 2
        if execute(mid)[1] is None:
            high = mid
        else:
            low = mid
    assert high > 1 and execute(high - 1)[1] is not None
    assert execute(high)[1] is None
    return high


def observed(n, floor):
    config = dict(floor=floor, move=9990, fee=1, cap=1)
    trace = []
    try:
        for stage, state in history(n, config=config, trace=trace):
            if stage == "insured":
                return state, trace
    except ValueError:
        if not trace or not trace[-1][1] or trace[-1][2] != MAX:
            raise
        return None, trace
    raise AssertionError("missing insured state")


def synthetic(base, floor):
    for off, size, value in ((502,16,floor), (518,16,floor+1), (638,8,9990), (574,8,1), (582,16,1)):
        base = mutate(base, 0, off, number(value, size))
    return base


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    assert sha256(original).hexdigest() == ORIGINAL
    candidate = Path(sys.argv[2]).read_bytes() if len(sys.argv) > 2 else build()
    digest = sha256(candidate).hexdigest()
    if len(sys.argv) > 3 and digest != sys.argv[3]:
        raise ValueError("candidate hash mismatch")
    print("candidate", len(candidate), digest, flush=True)
    rows, transitions = [], []
    for capacity in (1, 2, 5):
        default = next(state for name, state in history(capacity) if name == "insured")
        for label, floor, *_ in CASES:
            if not label.startswith("span-"):
                continue
            live, trace = observed(capacity, floor)
            state = synthetic(default, floor)
            for step, (op, err, cost) in enumerate(trace):
                transitions.append((capacity, label, step, op, err, cost))
            if live is not None:
                assert state == live, (label, "different initialized snapshot")
                state = live
            for tag in (3, 4):
                def ref(lim):
                    return run(original, state, tag, 7, limit=lim)

                def trial(lim):
                    return run(candidate, state, tag, 7, limit=lim)

                a, b = first_success(ref), first_success(trial)
                common = max(a, b) if a and b else None
                if common:
                    left, right = ref(common), trial(common)
                    assert left[1] is None and left[:3] == right[:3]
                for budget in (None, MAX):
                    x, y = ref(budget), trial(budget)
                    assert x[2][1:] == y[2][1:]
                    same = x[:3] == y[:3]
                    rows.append((capacity, label, tag, "public" if live else "synthetic",
                                 budget or 200000, x[1], y[1], same, a, b, common,
                                 "matched" if same else ("retry" if common else "no shared success")))
    dest = out / ("budget-" + digest[:12])
    dest.mkdir(exist_ok=True)
    for name, headers, data in (
        ("limits", "capacity span tag setup budget upstream candidate exact first_upstream first_candidate first_shared action", rows),
        ("history", "capacity span step tag error cu", transitions),
    ):
        with (dest / (name + ".csv")).open("w", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(headers.split())
            w.writerows(data)
    assert len(rows) == 96
    diffs = [r for r in rows if not r[7]]
    print("all", Counter((r[3], r[-1]) for r in rows))
    for row in diffs:
        if row[0] == 2:
            print(row[:5], row[8:])
    # A disposition never replaces the strict result.
    if diffs:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
