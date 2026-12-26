"""Check account validation order and repeated instruments in existing histories."""
from check_v16_extended import history
from check_v16 import build, original, run, mutate, number, out
import csv


def scenarios(state, open_state):
    # Keep mint and owner errors simultaneous and change the supplied vault.
    bad_mint = mutate(state, 2, 0, bytes(32))
    bad_owner = mutate(state, 2, 32, bytes(32))
    both = mutate(bad_mint, 2, 32, bytes(32))
    for name, st in (("mint_owner", both), ("user_mint", bad_mint),
                     ("user_owner", bad_owner), ("delegate", mutate(state, 3, 72, b"\1"))):
        for fault in ("", "wrong_ata", "wrong_pda"):
            yield name, st, fault
    # Duplicate one fully initialized leg from an upstream trade.
    fixture = mutate(open_state, 1, 356 + 144, open_state[1].data[356:500])
    fixture = mutate(fixture, 1, 348, number(3, 8))
    yield "duplicate", fixture, ""
    yield "duplicate_hidden", mutate(fixture, 1, 348, number(1, 8)), ""
    yield "open_control", open_state, ""
    for label, st in (("inactive", state), ("active", open_state)):
        for field, size, value in ((0, 1, 2), (13, 1, 2), (142, 1, 2), (143, 1, 2),
                                   (46, 16, 1 << 127), (62, 16, 1 << 127)):
            yield f"{label}_{field}", mutate(st, 1, 356 + field, number(value, size)), ""
    for field in (164, 308):
        yield f"minimum_{field}", mutate(state, 1, field, number(1 << 127)), ""
    for floor, mm, move, fee, cap in (
        (10**16, 8000, 100, 0, 0), (10**20, 0, 100, 0, 0),
        (10**19, 0, 100, 0, 0), (10**18, 0, 100, 0, 0),
        (10**18 - 1, 0, 100, 0, 0), (10**10, 5000, 1000, 100, 5000),
        (10**12, 10000, 9900, 1, 30), (4, 10000, 9990, 1, 500),
        (500, 10000, 9999, 1, 30),
    ):
        st = state
        for off, size, v in [(502, 16, floor), (518, 16, floor + 1), (550, 8, mm),
                             (638, 8, move), (574, 8, fee), (582, 16, cap)]:
            st = mutate(st, 0, off, number(v, size))
        yield f"margin_{floor}_{mm}_{move}", st, ""
    for n in (10**16, 10**19, 10**20):
        high = mutate(mutate(state, 0, 502, number(n)), 0, 518, number(n + 1))
        yield f"floor_{n}", high, ""


def credits(state):
    for available, ceiling in (
        (1, 3), (5, 13), (10**6, 10**9), (10**10, 10**12),
        (10**12, 3 * 10**12), (2**64, 2**72), (10**27, 3 * 10**27),
    ):
        st = state
        for account, pos, size, value in (
            (0, 2281, 16, ceiling), (0, 2313, 16, available),
            (0, 2441, 16, available * 10**12 // ceiling),
            (1, 2664, 8, 1), (1, 2672, 16, 1),
        ):
            st = mutate(st, account, pos, number(value, size))
        yield f"backed_{available}_{ceiling}", st, ""



def main(binary=None, directory=None):
    if not __debug__:
        raise RuntimeError("assertions required")
    if binary is None:
        binary = build()
    from hashlib import sha256
    print("candidate", sha256(binary).hexdigest())
    rows = []
    bad = []
    for count in (2, 5):
        states = dict(history(count))
        for name, st, fault in [*scenarios(states["two_funded"], states["open0"]), *credits(states["insured"])]:
            for tag in (3, 4):
                if fault == "wrong_pda" and tag == 3:
                    continue
                for amount in (0, 7):
                    ref = run(original, st, tag, amount, fault)
                    now = run(binary, st, tag, amount, fault)
                    row = (count, name, fault, tag, amount, ref[1], now[1],
                           ref[:3] == now[:3], ref[-1], now[-1])
                    rows.append(row)
                    if not row[7]:
                        bad.append(row)
    with ((directory or out) / "v16-order.csv").open("w", newline="") as output:
        table = csv.writer(output)
        table.writerow(("capacity", "case", "fault", "tag", "amount", "original_status",
                        "candidate_status", "matched", "original_cu", "candidate_cu"))
        table.writerows(rows)
    print("paired", len(rows), "mismatches", len(bad), "accepted", sum(not r[5] for r in rows),
          "higher CU", sum(r[9] > r[8] for r in rows))
    for row in bad[:8]:
        print(row)
    if bad or len(rows) != 368 or any(r[9] > r[8] for r in rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
