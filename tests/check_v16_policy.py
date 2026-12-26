"""Compare public market policy instructions on a pinned Rootbit frontend and LiteSVM."""

from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_v16 import (
    Account, FailedTransactionMetadata, Instruction, LiteSVM, Meta, Transaction,
    base, key, market, mutate, number, original, out, payer, program,
    signer, system,
)
from check_v16_extended import checks, history, peer


CONTROL = "8c1d180ec7a0a37edb07069615e33e26659998452c0cbc0f4f4e9b22351bc961"
NAMES = {37: "liquidation", 49: "maintenance", 58: "redirect", 59: "init", 38: "resolve"}


def arguments(tag):
    if tag == 38:
        return [(1, 1), (5, 41), (6_480_000, 10_000_000), (0, 1), (1, 0),
                (6_480_001, 1), (1, 10_000_001), (2**64 - 1, 1)]
    if tag == 59:
        return [(v,) for v in (0, 1, 2**32, 2**64 - 1, 2**64, 2**128 - 1)]
    return [(v,) for v in (0, 1, 5_000, 10_000, 10_001, 65_535)]


def fields(tag, values):
    # Independent expected byte deltas from the original WrapperConfigV16.
    if tag == 38:
        return ((152, number(values[0], 8)), (160, number(values[1], 8)))
    if tag == 59:
        return ((128, number(values[0])),)
    return (({37: 194, 49: 196, 58: 446}[tag], number(values[0], 2)),)


def encode(tag, values):
    return bytes([tag]) + b"".join(number(v, {38: 8, 59: 16}.get(tag, 2)) for v in values)


def trial(binary, initial, ops, slot, flags):
    vm = LiteSVM()
    vm.add_program(program, binary)
    vm.warp_to_slot(slot)
    assert vm.get_clock().slot == slot
    flags = set(flags.split())
    wallet = peer if "other" in flags else signer
    signed = "unsigned" not in flags
    assert wallet.pubkey() != market
    empty = Account(10**7, b"", system)
    vm.set_account(wallet.pubkey(), empty)
    vm.set_account(payer.pubkey(), Account(10**10, b"", system))
    vm.set_account(market, initial)
    metas = [Meta(wallet.pubkey(), signed, False), Meta(market, False, "readonly" not in flags)]
    if "missing" in flags:
        metas = metas[:1]
    extras = []
    if "alias" in flags:
        metas.append(Meta(market, False, False))
    if "extra" in flags or "two" in flags:
        extras = [key(73), key(74)] if "two" in flags else [key(73)]
        for extra in extras:
            vm.set_account(extra, empty)
            metas.append(Meta(extra, False, False))
    ixs = []
    for tag, values in ops:
        msg = encode(tag, values)
        if "short" in flags:
            msg = msg[:-1]
        if "long" in flags:
            msg += bytes([0])
        if "empty" in flags:
            msg = b""
        if "unknown" in flags:
            msg = bytes([255])
        ixs.append(Instruction(program, msg, metas))
    tx = Transaction.new_signed_with_payer(
        ixs, payer.pubkey(), [payer, wallet] if signed else [payer], vm.latest_blockhash(),
    )
    res = vm.send_transaction(tx)
    failed = isinstance(res, FailedTransactionMetadata)
    meta = res.meta() if failed else res
    after = vm.get_account(market)
    assert vm.get_account(wallet.pubkey()) == empty
    for extra in extras:
        assert vm.get_account(extra) == empty
    assert vm.get_account(payer.pubkey()) == Account(10**10 - meta.fee(), b"", system)
    expected = bytearray(initial.data)
    if not failed:
        for tag, values in ops:
            for pos, data in fields(tag, values):
                expected[pos:pos + len(data)] = data
    assert after == Account(initial.lamports, bytes(expected), initial.owner,
                            initial.executable, initial.rent_epoch)
    inner = tuple(tuple(group) for group in meta.inner_instructions())
    assert not any(inner)
    return (str(res.err()) if failed else "", after, meta.fee(), inner,
            bytes(tx), meta.compute_units_consumed())


def scenarios(envelope, combined, layouts):
    baseline = dict(history(2))["insured"]
    state = baseline[0]
    if layouts:
        for tag in NAMES:
            first = arguments(tag)[1]
            for cap in (0, 1, 3, 2**32 - 1):
                altered = mutate(baseline, 0, 745, number(cap, 4))
                yield f"capacity_{cap}", altered[0], [(tag, first)], 0, ""
            for length in (0, 15, 16, 495, 1189, 1190, 1191, 2987, 2988, 4783, 4785):
                data = (state.data + bytes(1))[:length]
                altered = Account(state.lamports, data, state.owner)
                yield f"length_{length}", altered, [(tag, first)], 0, ""
        return
    if combined:
        for tag in NAMES:
            for flags in ("short missing", "short extra", "unsigned extra", "alias",
                          "two", "readonly alias", "long readonly", "unsigned missing"):
                yield "combined", state, [(tag, arguments(tag)[1])], 0, flags
        for flags in ("empty", "empty missing", "unknown", "unknown missing"):
            yield "combined", state, [(37, (0,))], 0, flags
        return
    if envelope:
        for tag in NAMES:
            for flags in ("short", "long", "extra", "missing", "short unsigned"):
                yield "envelope", state, [(tag, arguments(tag)[0])], 0, flags
        return
    for count in (1, 2, 5):
        for stage, snapshot in history(count):
            for tag in NAMES:
                for values in arguments(tag):
                    yield f"history_{count}_{stage}", snapshot[0], [(tag, values)], 0, ""
    for tag in NAMES:
        first, last = arguments(tag)[1], arguments(tag)[-1]
        for flags in ("unsigned", "readonly", "unsigned readonly", "other", "other readonly"):
            for values in (first, last):
                yield "priority", state, [(tag, values)], 0, flags
        foreign = Account(state.lamports, state.data, key(77))
        for flags in ("", "readonly", "unsigned"):
            yield "owner", foreign, [(tag, first)], 0, flags
        for position, value in ((0, bytes(8)), (8, bytes(2)), (10, bytes(1)),
                                (16, bytes(32)), (1058, bytes([3]))):
            altered = mutate(baseline, 0, position, value)
            for values in (first, last):
                yield f"offset_{position}", altered[0], [(tag, values)], 0, ""
        for name, altered in checks(baseline):
            yield "validation_" + name, altered[0], [(tag, first)], 0, ""
    for last_good in (0, 7, 21):
        altered = mutate(baseline, 0, 152, number(10, 8))
        altered = mutate(altered, 0, 168, number(last_good, 8))
        for slot in (0, last_good + 9, last_good + 10, last_good + 11):
            for flags in ("", "other"):
                yield f"clock_{last_good}", altered[0], [(38, (1, 2))], slot, flags
    # A later error rolls back an earlier successful write, including on stale reconfiguration.
    batch = [(tag, arguments(tag)[1]) for tag in NAMES]
    yield "batch", state, batch, 0, ""
    yield "overwrite", state, batch + [(37, (222,)), (59, (7,))], 0, ""
    for tag in NAMES:
        yield "rollback", state, batch + [(tag, arguments(tag)[-1])], 0, ""
    slot = int.from_bytes(state.data[168:176], "little") + 3
    yield "reconfigure_expired", state, [(38, (3, 9)), (38, (120, 5))], slot, ""


def compare(binary, kind, lane):
    report = out / f"v16-policy-{kind}-{lane}.csv"
    rows = []
    totals = Counter()
    for label, acc, ops, slot, flags in scenarios(lane == "envelope", lane == "combined", lane == "layouts"):
        ref = trial(original, acc, ops, slot, flags)
        now = trial(binary, acc, ops, slot, flags)
        assert ref[4] == now[4]
        tag = ops[-1][0]
        row = (label, tag, repr(ops), slot, flags, ref[0], now[0], ref[1] == now[1],
               ref[2] == now[2], ref[3] == now[3], ref[-1], now[-1], ref[:-1] == now[:-1])
        if not row[-1]:
            print("DIFF", row, flush=True)
        if label == "reconfigure_expired":
            assert "InstructionErrorCustom(27)" in ref[0] and "((1," in ref[0]
        if label.startswith("clock_") and not flags:
            expired = slot >= int(label.split("_")[-1]) + 10
            assert bool(ref[0]) == expired
        totals["batch" if len(ops) > 1 else tag, bool(ref[0]), now[-1] > ref[-1]] += 1
        rows.append(row)
    with report.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("case", "last_tag", "operations", "slot", "flags", "original",
                         "candidate", "accounts", "fees", "cpi", "original_cu",
                         "candidate_cu", "matched"))
        writer.writerows(rows)
    print("pairs", len(rows), "unique", len({r[:5] for r in rows}),
          "matches", sum(r[-1] for r in rows))
    expected = {"envelope": 25, "combined": 44, "layouts": 75, "policy": 1632}[lane]
    assert len(rows) == len({r[:5] for r in rows}) == expected
    print("by tag, rejection, higher CU", dict(totals))
    print("report", report, sha256(report.read_bytes()).hexdigest())
    accepted = {"envelope": 5, "combined": 10, "layouts": 30, "policy": 629}[lane]
    assert sum(not r[5] for r in rows) == accepted
    return all(r[-1] for r in rows)
