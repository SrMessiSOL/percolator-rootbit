"""Compare signed transfer pairs on a fixed set of language-level contracts."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_transfers import Account, number, system
from transfer_vm import mutate, run


ORIGINAL = "8c1d180ec7a0a37edb07069615e33e26659998452c0cbc0f4f4e9b22351bc961"


def edit(state, index, *changes):
    for offset, width, value in changes:
        state = mutate(state, index, offset, number(value, width))
    return state


def replace(state, index, *, data=None, owner=None):
    state = list(state)
    acc = state[index]
    state[index] = Account(acc.lamports, acc.data if data is None else data,
                           acc.owner if owner is None else owner)
    return state


def cases(states):
    funded, traded = states["insured"], states["open0"]
    for name in ("two_funded", "insured", "open0", "open1", "closed0", "closed1", "resolved"):
        yield "history", name, states[name], ""
    for account, label in enumerate(("market", "portfolio", "user", "custody")):
        yield "flags", label + "_readonly", funded, "readonly" + str(account)
        yield "owner", label, replace(funded, account, owner=system), ""
        body = funded[account].data
        for shape, data in (("short", body[:-1]), ("extended", body + b"\0")):
            yield "length", label + "_" + shape, replace(funded, account, data=data), ""
    yield "flags", "missing_signature", funded, "unsigned"
    yield "address", "noncanonical", funded, "wrong_ata"
    yield "address", "wrong_authority", funded, "wrong_pda"
    yield "cpi", "rejected", funded, "callee_failure"
    for i, who in ((2, "user"), (3, "custody")):
        for field, offset, width, v in (
            ("mint", 0, 32, 0), ("authority", 32, 32, 0),
            ("uninitialized", 108, 1, 0), ("frozen", 108, 1, 2),
            ("delegated", 72, 4, 1), ("close_authority", 129, 4, 1),
            ("delegate_encoding", 72, 4, 2), ("close_encoding", 129, 4, 2),
            ("native_encoding", 109, 4, 2), ("empty", 64, 8, 0),
        ):
            yield "token", who + "_" + field, edit(funded, i, (offset, width, v)), ""
    for group, index, changes in (
        ("header", 0, (("magic", 0, 8, 0), ("version", 8, 2, 15), ("kind", 10, 1, 2),
                       ("capacity", 745, 4, 1), ("mode", 1058, 1, 1))),
        ("portfolio", 1, (("magic", 0, 8, 0), ("version", 8, 2, 15), ("kind", 10, 1, 1),
                          ("identity", 48, 32, 0), ("owner", 116, 32, 0),
                          ("group", 16, 32, 0), ("provenance", 112, 4, 0),
                          ("authority", 80, 32, 0), ("reserved", 180, 16, 1),
                          ("credits", 308, 16, 1), ("spent", 212, 16, 1))),
        ("engine", 0, (("max_assets", 496, 2, 0), ("slots", 498, 4, 3),
                       ("floor", 502, 16, 0), ("margin", 550, 8, 10001),
                       ("rate", 574, 8, 10001), ("tail", 744, 1, 0))),
        ("wrapper", 0, (("mint", 48, 32, 0), ("share", 194, 2, 10001),
                        ("stale_window", 232, 8, 1), ("oracle", 209, 1, 4))),
        ("shape", 0, (("activated", 997, 8, 1), ("app_time", 1037, 8, 1),
                      ("capture", 1099, 1, 2), ("recovery", 1056, 1, 2),
                      ("backing", 893, 16, 1_000_000_000_000),
                      ("source", 877, 16, 1), ("snapshot", 1100, 1, 1))),
    ):
        for name, off, width, v in changes:
            yield group, name, edit(funded, index, (off, width, v)), ""
    for n in (19, 20, 21):
        yield "clock", str(n), edit(funded, 0, (152, 8, n)), "stale"
    for name, state in (("empty", funded), ("leg", traded)):
        market_id = int.from_bytes(state[0].data[1702:1710], "little")
        for final, adl in ((0, 0), (1, 0), (1, 1)):
            for side in (0, 1):
                close = edit(state, 1, (9057, 1, 1), (9058, 1, final), (9060, 8, 1),
                             (9072, 8, market_id), (9080, 1, side), (9193, 16, adl))
                yield "close", f"{name}_final{final}_adl{adl}_side{side}", close, ""
    for name, off, size, value in (
        ("side", 13, 1, 2), ("market_id", 5, 8, 0), ("weight", 86, 16, 0),
        ("index", 1, 4, 2), ("epoch", 78, 8, 1),
    ):
        yield "leg", name, edit(traded, 1, (356 + off, size, value)), ""
    for name, updates in (
        ("empty", ((9305, 1, 1), (9306, 1, 1))),
        ("paid", ((9305, 1, 1), (9306, 1, 1), (9241, 16, 10**12),
                  (9273, 16, 1), (9289, 16, 1))),
        ("unfunded", ((9305, 1, 1), (9273, 16, 1))),
        ("partial", ((9305, 1, 1), (9241, 16, 2 * 10**12),
                     (9273, 16, 2), (9289, 16, 1))),
    ):
        yield "receipt", name, edit(funded, 1, *updates), ""
    # The original asset decoder runs only when the portfolio refers to an
    # asset. Cover the same wire fields through an active leg and a claim.
    claim = edit(funded, 0, (2281, 16, 1), (2313, 16, 1), (2441, 16, 10**12))
    claim = edit(claim, 1, (2664, 8, 1), (2672, 16, 1))
    for path, state in (("leg", traded), ("claim", claim)):
        for name, offset, width, value in (
            ("lifecycle", 16, 1, 6), ("mode_long", 497, 1, 3), ("mode_short", 498, 1, 3),
            *((f"signed{j}", 81 + 16 * j, 16, 1 << 127) for j in range(8)),
        ):
            yield "asset", f"{path}_{name}", edit(state, 0, (1702 + offset, width, value)), ""
    for name, adjusted in (
        ("funded", claim), ("unfunded", edit(claim, 0, (2281, 16, 0))),
        ("ins_unaligned", edit(claim, 0, (2393, 16, 1))),
        ("live_unaligned", edit(claim, 0, (2393, 16, 10**12), (2409, 16, 1))),
        ("prior_unaligned", edit(claim, 0, (2393, 16, 10**12), (2425, 16, 1))),
        ("occupied_unconfigured", edit(claim, 1, (2660, 4, 4))),
        ("duplicate", mutate(claim, 1, 2856, claim[1].data[2660:2856])),
        ("empty_tag", edit(funded, 1, (2660, 4, 1))),
        ("rate", edit(claim, 0, (2441, 16, 10**12 - 1))),
        ("compressed_tail", mutate(edit(claim, 1, (2672, 16, 0)), 1, 8736,
                                   claim[1].data[2660:2856])),
    ):
        yield "domain", name, adjusted, ""
    for name, offset, width, value in (
        ("bad_storage", 745, 4, 3), ("zero_capacity", 745, 4, 0),
        ("no_assets", 496, 2, 0), ("stale_flag", 1055, 1, 2),
        ("pressure_flag", 1054, 1, 2), ("hlock_flag", 1053, 1, 2),
        ("last_activation", 1005, 8, 2**63), ("next_id", 1013, 8, 0),
        ("matured", 845, 16, 1), ("ceiling", 829, 16, 1),
        ("insured", 765, 16, 10**12), ("reserved", 909, 16, 10**12),
        ("budget", 925, 16, 10**12), ("totals", 781, 16, 10**11),
        ("group", 464, 32, 0),
    ):
        yield "bounds", name, edit(funded, 0, (offset, width, value)), ""
    for name, state in (
        ("equity_zero", edit(funded, 1, (308, 16, -499_999_993))),
        ("equity_negative", edit(funded, 1, (308, 16, -499_999_994))),
        ("loss_stale", edit(funded, 1, (164, 16, -1))),
        ("credit_min", edit(funded, 1, (308, 16, -(1 << 127)))),
        ("pnl_min", edit(funded, 1, (164, 16, -(1 << 127)))),
        ("pnl_positive", edit(funded, 1, (164, 16, 1))),
        ("reserve_equal", edit(funded, 1, (164, 16, 1), (180, 16, 1))),
        ("settled_equal", edit(funded, 1, (196, 16, 1), (212, 16, 1))),
    ):
        yield "equity", name, state, ""
    for loss in (1, 499_999_993, 499_999_994, 500_000_000, 500_000_001):
        state = edit(edit(funded, 1, (164, 16, -loss)), 0, (973, 8, 1))
        yield "loss", str(loss), state, ""


def expected_accounts(state, tag, amount):
    """Reconstruct each complete post-state independently of both programs.

    This oracle is only for successfully committed rows of this fixture
    corpus. No user delegate or wrapped native token CPI is generated.
    """
    data = [bytearray(acc.data) for acc in state]

    def read(index, offset, width=16, signed=False):
        return int.from_bytes(data[index][offset:offset + width], "little", signed=signed)

    def write(index, offset, value, width=16):
        data[index][offset:offset + width] = value.to_bytes(width, "little")

    # Compaction happens before either public operation, even for amount 0.
    data[1].extend(bytes(max(0, 9419 - len(data[1]))))
    domains = [data[1][i:i + 196] for i in range(2660, 8932, 196)]
    packed = b"".join(d for d in domains if any(d[12:]))
    data[1][2660:8932] = packed.ljust(6272, b"\0")
    if amount:
        delta = amount if tag == 3 else -amount
        realized = max(0, -read(1, 164, signed=True)) if tag == 4 else 0
        if realized:
            write(0, 973, read(0, 973, 8) - 1, 8)
            write(1, 164, 0)
            write(1, 196, read(1, 196) + realized)
        write(1, 9052, 0, 1)
        write(1, 148, read(1, 148) + delta - realized)
        write(0, 781, read(0, 781) + delta - realized)
        write(0, 749, read(0, 749) + delta)
        write(2, 64, read(2, 64, 8) - delta, 8)
        write(3, 64, read(3, 64, 8) + delta, 8)
    return [Account(acc.lamports, bytes(buf), acc.owner, acc.executable, acc.rent_epoch)
            for acc, buf in zip(state, data)]


def aggregate_cases(states):
    """Additional policy controls outside the first two recorded matrices."""
    s = states["insured"]
    for name, state in (
        ("both_group", edit(edit(s, 0, (464, 32, 0)), 1, (16, 32, 0))),
        ("high_capital", edit(s, 1, (148, 16, 2 * 10**9))),
        ("total_low", edit(s, 0, (781, 16, 0))),
        ("equity_overflow", edit(s, 1, (164, 16, 2**127 - 1))),
        ("bad_cap", edit(s, 0, (749, 16, 10**16 + 1))),
        ("settled_max", edit(s, 1, (196, 16, 2**128 - 1))),
    ):
        yield "aggregate", name, state, ""


def inputs(states, matrix=cases):
    for group, name, state, flag in matrix(states):
        for tag in (3, 4):
            if flag == "wrong_pda" and tag != 4:
                continue
            for amount in (0, 7):
                yield group, name, tag, amount, state, flag


def compare(binary, states, matrix=cases):
    from check_v16 import original
    for group, name, tag, amount, state, flag in inputs(states, matrix):
        first = run(original, state, tag, amount, flag)
        second = run(binary, state, tag, amount, flag)
        if first[1] is None:
            assert expected_accounts(state, tag, amount) == first[0], (group, name, tag, amount)
        assert first[2][1:] == second[2][1:], "different signed messages or fees"
        yield (group, name, tag, amount, first[1], second[1], first[0] == second[0],
               first[2][0] == second[2][0], first[:3] == second[:3], first[3], second[3])


def summarize(paths):
    from check_v16 import out
    import re

    def status(text):
        if not text:
            return "ok"
        code = re.search(r"Custom\(([0-9]+)\)", text)
        return "custom " + code[1] if code else text

    groups = []
    for path in paths:
        with path.open(newline="") as source:
            groups.append(list(csv.DictReader(source)))
    assert all(len(rows) == 678 for rows in groups)
    dest = out / "CONTRACT.csv"
    with dest.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("group case tag amount reference c13 pair integrated c13_equal pair_equal "
                         "integrated_equal ref_cu c13_cu pair_cu integrated_cu").split())
        for rows in zip(*groups, strict=True):
            old, revised, integrated = rows
            keys = "group case tag amount original ref_cu".split()
            assert all(old[k] == revised[k] == integrated[k] for k in keys)
            writer.writerow([old[k] for k in keys[:4]] + [status(old["original"])]
                            + [status(r["candidate"]) for r in rows]
                            + [r["exact"] for r in rows] + [old["ref_cu"]]
                            + [r["rb_cu"] for r in rows])
    print("summary", sha256(dest.read_bytes()).hexdigest())


def main():
    from check_v16 import build, original, out
    from check_v16_extended import history
    parser = argparse.ArgumentParser()
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--core", action="store_true", help="only the initial 654 rows")
    parser.add_argument("--summarize", nargs=3, type=Path, metavar=("C13", "PAIR", "INTEGRATED"))
    args = parser.parse_args()
    if not __debug__ or sha256(original).hexdigest() != ORIGINAL:
        raise SystemExit("requires assertions and pinned upstream")
    if args.summarize:
        if args.core or args.candidate:
            parser.error("pass only the three raw reports to --summarize")
        return summarize(args.summarize)
    binary = args.candidate.read_bytes() if args.candidate else build()
    digest = sha256(binary).hexdigest()
    print("candidate", digest, flush=True)
    states = dict(history(2))
    rows = list(compare(binary, states))
    assert len(rows) == 654
    if not args.core:
        rows.extend(compare(binary, states, aggregate_cases))
    dest = out / ("v16-contract-" + digest[:12] + ("-core" if args.core else "") + ".csv")
    with dest.open("w", newline="") as stream:
        table = csv.writer(stream, lineterminator="\n")
        table.writerow("group case tag amount original candidate accounts cpi exact ref_cu rb_cu".split())
        table.writerows(rows)
    print("csv", dest, sha256(dest.read_bytes()).hexdigest())
    assert len({r[:4] for r in rows}) == len(rows) == (654 if args.core else 678)
    diffs = [r for r in rows if not r[8]]
    print("pairs", len(rows), "matched", len(rows) - len(diffs),
          "same acceptance", sum((r[4] is None) == (r[5] is None) for r in rows))
    print("reference accepted", sum(r[4] is None for r in rows))
    print("candidate-only", sum(r[4] is not None and r[5] is None for r in rows))
    print("reference-only", sum(r[4] is None and r[5] is not None for r in rows))
    print("differences", Counter(r[0] for r in diffs))
    for row in diffs[:5]:
        print(row)
    if diffs:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
