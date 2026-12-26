"""Measure a paired preflight separately from the original strict gate."""
import csv
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_v16 import original, run, out, Transaction
from check_v16_extended import history
from budget_compat import compare_limits
from fee_oracle.budget_boundary import observed, synthetic, MAX
from fee_oracle.edge_replay import CASES, ORIGINAL


def resolved(receipt):
    # A new budget instruction adds a program to the transaction key table.
    # Resolve compiled indices only across messages. Within each pair all
    # raw signed bytes and all raw CPIs must still be identical.
    inner, wire, _ = receipt[2]
    keys = Transaction.from_bytes(wire).message.account_keys
    return receipt[0], [(keys[i.program_id_index], tuple(keys[j] for j in i.accounts),
                         bytes(i.data)) for i in inner]


def main():
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit("check_plans.py ARTIFACTS CANDIDATE EXPECTED_SHA256 (assertions required)")
    candidate = Path(sys.argv[2]).read_bytes()
    digest = sha256(candidate).hexdigest()
    assert digest == sys.argv[3] and sha256(original).hexdigest() == ORIGINAL
    rows = []
    base = dict(history(2))["insured"]
    for label, floor, *_ in CASES:
        if not label.startswith("span-"):
            continue
        live, _ = observed(2, floor)
        state = synthetic(base, floor)
        if live:
            assert live == state
            state = live
        for tag in (3, 4):
            for count in (1, 2):
                def simulate(binary, budget):
                    return run(binary, state, tag, 7, limit=budget, repeat=count)

                for limit in (None, MAX):
                    x, y = (simulate(e, limit) for e in (original, candidate))
                    plan = compare_limits(lambda b: simulate(original, b),
                                          lambda b: simulate(candidate, b),
                                          limit=limit, default=count * 200_000, effects=resolved)
                    matched = x[:3] == y[:3]
                    assert matched == (plan.action in ("equal", "same rejection"))
                    if plan.limit:
                        a, b = (simulate(e, plan.limit) for e in (original, candidate))
                        assert a[1] is None and a[:3] == b[:3]
                        assert a[2][1] != x[2][1]
                    rows.append((label, "public" if live else "synthetic", tag, count,
                                 limit or count * 200_000, x[1], y[1], x[3], y[3],
                                 matched, plan.action, plan.limit))
    dest = out / ("budget-" + digest[:12])
    dest.mkdir(exist_ok=True)
    with (dest / "plans.csv").open("w", newline="") as stream:
        w = csv.writer(stream, lineterminator="\n")
        w.writerow("span setup tag count budget upstream candidate ref_cu candidate_cu strict action proposed_limit".split())
        w.writerows(rows)
    assert len(rows) == 64
    for n in (1, 2):
        subset = [r for r in rows if r[3] == n]
        print("instructions", n, "strict", sum(r[9] for r in subset), "/", len(subset),
              Counter(r[10] for r in subset))
        assert all(r[10] in ("rebuild", "equal", "same rejection")
                   for r in subset if r[1] == "public")
        assert all(not r[11] for r in subset if r[1] == "synthetic")
        assert sum(r[10] == "rebuild" for r in subset) == 4
        # Exhaustion in different instructions remains a strict difference.
        assert sum(r[10] == "different" for r in subset) == (4 if n == 2 else 0)
    assert sum(r[3] == 1 and r[10] == "rebuild" for r in rows) == 4
    assert sum(r[3] == 1 and r[10] == "blocked" for r in rows) == 4
    print("Preflight checks only. The strict gate remains separate.")


if __name__ == "__main__":
    main()
