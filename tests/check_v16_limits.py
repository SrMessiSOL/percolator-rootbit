"""Budget sensitivity. Always report all pairs including unresolved cases."""
import csv
from check_v16_extended import history
from check_v16 import run, original, mutate, number, build, out


def main(binary=None, directory=None):
    if not __debug__:
        raise RuntimeError("assertions required")
    if binary is None:
        binary = build()
    from hashlib import sha256
    print("candidate", sha256(binary).hexdigest())
    state = dict(history(2))["insured"]
    rows = []
    for floor, margin, move, cap in (
        (10000, 10000, 9999, 1), (1000, 10000, 9990, 1),
        (2500, 10000, 9990, 5), (100000, 10000, 9999, 10),
        (1000, 5000, 4990, 5), (5000, 9000, 8990, 4),
    ):
        st = state
        for pos, size, value in ((502, 16, floor), (518, 16, floor + 1), (550, 8, margin),
                                 (638, 8, move), (574, 8, 1), (582, 16, cap)):
            st = mutate(st, 0, pos, number(value, size))
        for tag in (3, 4):
            for budget in (None, 1400000):
                ref = run(original, st, tag, 7, limit=budget)
                now = run(binary, st, tag, 7, limit=budget)
                assert ref[0] == now[0] and ref[2] == now[2], "state, transaction, CPI or fees differ"
                assert bool(ref[1]) == bool(now[1]), "different success/rollback decision"
                rows.append((floor, margin, move, cap, tag, budget or "default",
                             ref[1], now[1], ref[:3] == now[:3], ref[-1], now[-1]))
    with ((directory or out) / "v16-limits.csv").open("w", newline="") as report:
        writer = csv.writer(report)
        writer.writerow(("floor", "margin", "move", "cap", "tag", "budget",
                         "control", "candidate", "matched", "control_cu", "candidate_cu"))
        writer.writerows(rows)
    if len(rows) != 24:
        raise RuntimeError("incomplete budget comparison")
    for r in rows:
        if r[4] == 3:
            print(r[0], r[1], r[5], str(r[6])[-31:], str(r[7])[-23:], *r[8:])
    print("matched", sum(r[8] for r in rows), "of", len(rows))
    if not all(r[8] for r in rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
