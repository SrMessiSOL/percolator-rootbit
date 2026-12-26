"""Held-out neighbors. Record all results and fail for any strict mismatch."""

import csv
from hashlib import sha256
from pathlib import Path
import sys


FROZEN = "4efbb333449b739ab4eb31338239f7abcfd60b63f1b4381488cf5b061d81f7f3"
ORIGINAL = "8c1d180ec7a0a37edb07069615e33e26659998452c0cbc0f4f4e9b22351bc961"
# Name, floor, margin, move, fee bps, cap, minimum, funding e9. Each row uses
# one accrual slot. The two stressed control rows exercise the visit limit.
CASES = (
    ("moderate", 100, 1000, 500, 30, 90, 1, 150),
    ("tighter", 10, 500, 400, 25, 500, 0, 1200),
    ("tight-cap", 20, 500, 460, 40, 1, 1, 200),
    ("minimum", 5, 450, 400, 15, 10, 2, 110),
    ("rounding", 11, 7500, 6500, 1, 1, 0, 1),
    # Integer tail endpoint 3749. Move only the floor to vary the span.
    *((f"span-{3749 - f}", f, 10000, 9990, 1, 1, 0, 0)
      for f in (3720, 3640, 3610, 3560, 3050, 2800, 2570, 2460)),
    ("step-bound", 10001, 10000, 9999, 1, 1, 0, 1),
    ("long-valid", 60000, 10000, 9998, 1, 11, 0, 1),
    # Additional controls after reviewing the difference between a declared
    # fee rate and a positive applied fee. The linear slope uses the former.
    ("capped-zero", 1, 10000, 10000, 1, 0, 0, 0),
    ("fee-free", 1000, 9000, 8990, 0, 0, 0, 0),
    ("fee-free-funded", 1000, 9000, 8990, 0, 1, 0, 1),
)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    if len(sys.argv) not in (3, 4):
        raise SystemExit("edge_replay.py ARTIFACTS CANDIDATE [EXPECTED_SHA256]")
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from check_v16 import original, run, number, mutate
    from check_v16_extended import history
    from solders.compute_budget import ComputeBudget
    from solders.litesvm import LiteSVM

    candidate = Path(sys.argv[2]).read_bytes()
    digest = sha256(candidate).hexdigest()
    assert digest == (sys.argv[3] if len(sys.argv) == 4 else FROZEN)
    assert sha256(original).hexdigest() == ORIGINAL
    work = Path(sys.argv[1]) / "native-c12/alternate"
    work.mkdir(parents=True, exist_ok=True)
    initial = dict(history(2))["insured"]
    rows = []
    for name, floor, margin, move, fee, cap, minimum, funding in CASES:
        state = initial
        for offset, width, value in (
            (502, 16, floor), (518, 16, floor + 1), (550, 8, margin),
            (638, 8, move), (574, 8, fee), (582, 16, cap), (598, 16, minimum),
            (622, 8, funding),
        ):
            state = mutate(state, 0, offset, number(value, width))
        for tag in (3, 4):
            for limit in (200000, 1400000, 400000000):
                outcomes = []
                for binary in (original, candidate):
                    if limit == 400000000:
                        budget = ComputeBudget(False)
                        budget.compute_unit_limit = limit
                        vm = LiteSVM().with_compute_budget(budget)
                        outcomes.append(run(binary, state, tag, 7, vm=vm))
                    else:
                        explicit = limit if limit != 200000 else None
                        outcomes.append(run(binary, state, tag, 7, limit=explicit))
                control, trial = outcomes
                assert control[2][1:] == trial[2][1:]
                rows.append((
                    name, floor, margin, move, fee, cap, minimum, funding,
                    tag, limit, limit == 400000000, control[1], trial[1],
                    control[3], trial[3], control[:3] == trial[:3],
                ))
    assert len(rows) == len(CASES) * 6
    target = work / f"edges-{digest[:12]}.csv"
    with target.open("w", newline="") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow((
            "case", "floor", "margin", "move", "fee_bps", "cap", "minimum", "funding",
            "tag", "budget", "diagnostic", "ref_error", "candidate_error", "ref_cu",
            "candidate_cu", "match",
        ))
        writer.writerows(rows)
    print("candidate", digest)
    for limit in (200000, 1400000, 400000000):
        group = [r for r in rows if r[9] == limit]
        print(limit, "matched", sum(r[-1] for r in group), "of", len(group))
        for row in group:
            if not row[-1] and row[8] == 3:
                print(row[0], *row[11:15])
    if not all(row[-1] for row in rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
