"""Separate upstream histories and malformed-state regressions for v4 transfers."""

from check_v16 import (
    Account,
    LiteSVM,
    Meta,
    Instruction,
    Transaction,
    FailedTransactionMetadata,
    market,
    portfolio,
    user,
    vault,
    mint,
    token,
    owner,
    authority,
    program,
    payer,
    out,
    signer,
    system,
    key,
    spl,
    number,
    build,
    run,
    original,
    keys,
    mutate,
)
from solders.compute_budget import set_compute_unit_limit
from solders.keypair import Keypair

peer = Keypair.from_seed(bytes([51]) * 32)
other = peer.pubkey()
peer_portfolio = key(81)
peer_user = key(82)


def init_message(positions=1, trade_fee=0, *, floor=1, margin=10000, move=10000, fee=0, cap=0):
    nums = (
        0,
        10,
        1_000_000,
        floor,
        floor + 1,
        margin,
        10000,
        10000,
        trade_fee,
        fee,
        cap,
        0,
        move,
        1,
        0,
        1,
        1,
        1,
        1,
        10**16,
        0,
    )
    return (
        bytes([0])
        + number(positions, 2)
        + b"".join(number(v, 16 if i in (3, 4, 10, 11, 19, 20) else 8) for i, v in enumerate(nums))
    )


def history(n, trade_fee=0, *, config=None, trace=None):
    vm = LiteSVM()
    vm.add_program(program, original)

    def set_account(k, data=b"", pid=program):
        vm.set_account(k, Account(10**9, data, pid))

    for who in [owner, other, payer.pubkey()]:
        set_account(who, pid=system)
    set_account(mint, bytes(36) + number(2_000_000_000, 8) + bytes([6, 1]) + bytes(36), spl)
    set_account(market, bytes(1190 + 1797 * n))
    for p in (portfolio, peer_portfolio):
        set_account(p, bytes(9419))
    for t, w, c in [(user, owner, 10**9), (peer_user, other, 10**9), (vault, authority, 0)]:
        set_account(t, token(mint, w, c), spl)

    def send(msg, write, read=(), signers=(signer,)):
        vm.expire_blockhash()
        metas = [Meta(w.pubkey(), True, False) for w in signers]
        metas.extend(Meta(k, False, True) for k in write)
        metas.extend(Meta(k, False, False) for k in read)
        ix = Instruction(program, msg, metas)
        tx = Transaction.new_signed_with_payer(
            [set_compute_unit_limit(1_400_000), ix],
            payer.pubkey(),
            [payer, *signers],
            vm.latest_blockhash(),
        )
        result = vm.send_transaction(tx)
        if trace is not None:
            failure = isinstance(result, FailedTransactionMetadata)
            meta = result.meta() if failure else result
            trace.append((msg[0], str(result.err()) if failure else "", meta.compute_units_consumed()))
        if isinstance(result, FailedTransactionMetadata):
            raise ValueError((msg[0], result.err(), result.meta().logs()[-4:]))

    def snapshot():
        return [vm.get_account(k) for k in keys]

    send(init_message(n, trade_fee, **(config or {})), [market], [mint])
    for p, t, w in [(portfolio, user, signer), (peer_portfolio, peer_user, peer)]:
        send(bytes([1]), [market, p], signers=[w])
        send(bytes([3]) + number(500_000_000), [market, p, t, vault], [spl], [w])
    yield "two_funded", snapshot()
    send(bytes([9]) + number(100_000), [market, user, vault], [spl])
    yield "insured", snapshot()

    def trade(index, size):
        send(
            bytes([6])
            + number(index, 2)
            + number(size)
            + number(1_000_000, 8)
            + number(trade_fee, 8),
            [market, portfolio, peer_portfolio],
            signers=[signer, peer],
        )

    for i in range(n):
        trade(i, 1_000_000 if i % 2 == 0 else -1_000_000)
        yield f"open{i}", snapshot()
    for i in range(n):
        trade(i, -1_000_000 if i % 2 == 0 else 1_000_000)
        yield f"closed{i}", snapshot()

    send(bytes([19]), [market])
    yield "resolved", snapshot()


def checks(state):
    yield "secondary_equal", mutate(state, 0, 80, bytes(mint))
    for off, size, value in [
        (48, 32, 0),
        (192, 2, 1),
        (192, 2, 10000),
        (192, 2, 10001),
        (194, 2, 10001),
        (196, 2, 10001),
        (198, 2, 1),
        (198, 2, 10001),
        (204, 2, 10001),
        (206, 2, 1),
        (206, 2, 10001),
        (208, 1, 2),
        (209, 1, 1),
        (209, 1, 2),
        (209, 1, 3),
        (209, 1, 4),
        (210, 1, 1),
        (211, 1, 1),
        (212, 1, 2),
        (213, 1, 1),
        (442, 2, 1),
        (444, 2, 1),
        (446, 2, 10001),
        (496, 2, 0),
        (496, 2, 17),
        (498, 4, 0),
        (498, 4, 4),
        (502, 16, 0),
        (518, 16, 1),
        (534, 8, 11),
        (542, 8, 0),
        (550, 8, 10001),
        (558, 8, 10001),
        (566, 8, 10001),
        (574, 8, 10001),
        (582, 16, 10**36 + 1),
        (598, 16, 1),
        (614, 8, 0),
        (622, 8, 10001),
        (630, 8, 0),
        (638, 8, 0),
        (646, 8, 0),
        (654, 8, 0),
        (662, 8, 0),
        (670, 8, 0),
        (678, 16, 0),
        (694, 8, 10001),
        (702, 8, 10**9 + 1),
        (710, 8, 0),
        (710, 8, 10000),
        (718, 8, 10**9 + 1),
        (726, 8, 10**9 + 1),
        *((i, 1, 0) for i in range(734, 745)),
        (1056, 1, 2),
        (1057, 1, 1),
        (1056, 2, 1 + 256 * 7),
        (1056, 2, 1 + 256 * 8),
        (1099, 1, 1),
        (1099, 1, 2),
        (1188, 1, 1),
        (1189, 1, 1),
    ]:
        yield f"market_{off}_{value}", mutate(state, 0, off, number(value, size))
    def patch(st, *edits):
        for offset, width, v in edits:
            st = mutate(st, 0, offset, number(v, width))
        return st

    for off, value in [(550,0),(550,9999),(638,9999),(638,10001),(622,1)]:
        yield f"solvency_{off}_{value}", patch(state,(off,8,value))
    for lifetime in (170141183460,170141183461):
        yield f"funding_{lifetime}", patch(state,(638,8,1),(622,8,1),(630,8,lifetime))
    for move in (1,3333,3334,4000,5000,5001):
        yield f"floor_{move}", patch(state,(638,8,move),(550,8,5000))
    # At n=3 the floor covers a 6001 bps loss. At n=5 the loss
    # rounds up to 4 and the margin rounds down to 3.
    tail = patch(state,(502,16,2),(518,16,3),(550,8,7500))
    for move in (6000,6001,6666,6667):
        yield f"tail_{move}", patch(tail,(638,8,move))
    # At n=3 worst notional rounds to 5. A 2001 bps fee rounds to 2.
    charged = patch(state,(502,16,2),(518,16,3),(638,8,3500),(582,16,10))
    for rate in (2000,2001,2100):
        yield f"charged_tail_{rate}", patch(charged,(574,8,rate))
    for fee in (0,1):
        yield f"liquidation_min_{fee}", patch(state,(598,16,fee),(582,16,1),(638,8,5000))
        yield f"liquidation_bps_{fee}", patch(state,(574,8,fee),(582,16,1),(638,8,5000))
    fees = patch(state, (198,2,10), (206,2,9), (440,2,2), (442,2,1), (444,2,10000))
    yield "fees_both", fees
    yield "fees_one_short", patch(fees, (440,2,1))
    yield "fees_too_high", patch(fees, (442,2,10001))
    yield "insurance_enabled", patch(state, (192,2,9999), (216,8,1))
    yield "insurance_deposit_only", patch(state,(192,2,10000),(208,1,1))
    yield "insurance_full", patch(state, (192,2,10000), (216,8,1))
    hybrid = patch(state,(209,1,1),(210,1,1),(232,8,5),(240,8,7),(296,32,1))
    two = patch(hybrid, (210,1,2), (211,1,1), (328,32,1+2**128))
    three = patch(two, (210,1,3), (211,1,3), (360,32,2))
    yield "hybrid_one", hybrid
    yield "hybrid_two", two
    yield "hybrid_three", three
    for name, st, off, size, value in [
        ("hybrid_one_flags",hybrid,211,1,1),
        ("hybrid_zero_first",hybrid,296,32,0),
        ("hybrid_extra_feed",hybrid,360,32,3),
        ("hybrid_duplicate_second",two,328,32,1),
        ("hybrid_two_flags",two,211,1,2),
        ("hybrid_three_bad_flags",three,211,1,4),
        ("hybrid_duplicate_first",three,360,32,1),
        ("hybrid_duplicate_second_third",three,360,32,1+2**128),
        ("hybrid_three_zero_last",three,360,32,0),
        ("hybrid_zero_staleness",three,232,8,0),
        ("hybrid_zero_window",three,240,8,0),
        ("hybrid_bad_target",three,280,8,10**12+1),
    ]:
        yield name, patch(st, (off,size,value))
    ewma = patch(state, (209,1,2))
    auth = patch(state,(209,1,3),(264,8,0))
    yield "authorized_mark", auth
    yield "auth_mark_mismatch", patch(auth,(280,8,42))
    yield "auth_mark_fee", patch(auth,(272,8,1))
    for off,size,value in [(200,4,1),(204,2,1),(212,1,1),(232,8,1),(240,8,1),
                            (248,8,0),(248,8,10**12+1),(264,8,0),(296,32,1),
                            (392,8,1),(432,8,1)]:
        yield f"ewma_{off}_{value}", patch(ewma,(off,size,value))
    for off in (1100, 1188, 1189):
        for value in (1, 2):
            yield (
                f"captured_{off}_{value}",
                mutate(mutate(state, 0, 1099, b"\1"), 0, off, number(value, 1)),
            )


def main(binary=None, directory=None):
    import csv
    from collections import Counter
    from hashlib import sha256

    if not __debug__:
        raise RuntimeError("assertions required")
    if binary is None:
        binary = build()
    print("original", sha256(original).hexdigest(), "candidate", sha256(binary).hexdigest())
    rows = []
    mismatches = []

    def compare(label, n, fee, stage, state, tag, amount):
        ref = run(original, state, tag, amount)
        got = run(binary, state, tag, amount)
        match = ref[:3] == got[:3]
        rows.append(
            (
                label,
                n,
                fee,
                stage,
                tag,
                amount,
                "rejected" if ref[1] else "accepted",
                match,
                ref[3],
                got[3],
            )
        )
        if not match:
            mismatches.append(
                (n, fee, stage, tag, amount, ref[1], got[1], ref[0] == got[0], ref[2] == got[2])
            )
        return ref

    histories = 0
    for n in (1, 2, 5):
        for fee in (0, 10):
            for stage, state in history(n, fee):
                histories += 1
                if n == 2 and fee == 0 and stage == "insured":
                    for case, st in checks(state):
                        for tag in (3, 4):
                            compare("validation", n, fee, case, st, tag, 5)
                capital = int.from_bytes(state[1].data[148:164], "little")
                bitmap = int.from_bytes(state[1].data[348:356], "little")
                if stage.startswith("open"):
                    assert bitmap == (1 << (int(stage[4:]) + 1)) - 1
                elif stage.startswith("closed"):
                    assert bitmap == (1 << n) - (1 << (int(stage[6:]) + 1))
                else:
                    assert not bitmap
                for tag, amount in (
                    (3, 0),
                    (3, 1),
                    (3, 500_000_001),
                    (4, 0),
                    (4, 1),
                    (4, capital),
                    (4, capital + 1),
                ):
                    ref = compare("history", n, fee, stage, state, tag, amount)
                    if stage == "resolved":
                        assert ref[1] is not None
                    elif amount == 0 or (tag == 3 and amount == 1):
                        assert ref[1] is None
                    elif tag == 4 and amount == 1:
                        assert (ref[1] is not None) == bool(bitmap)

    assert histories == 50
    assert Counter(r[0] for r in rows) == {"validation": 274, "history": 350}
    report = (directory or out) / "v16-extra"
    report.mkdir(exist_ok=True)
    with (report / "extended.csv").open("w", newline="") as fh:
        writer = csv.writer(fh)
        writer.writerow(
            (
                "group",
                "capacity",
                "fee_bps",
                "stage",
                "tag",
                "amount",
                "control_status",
                "matched",
                "control_cu",
                "candidate_cu",
            )
        )
        writer.writerows(rows)
    for label in ("history", "validation"):
        group = [r for r in rows if r[0] == label]
        ok = [r for r in group if r[6] == "accepted"]
        print(
            label,
            len(group),
            "accepted",
            len(ok),
            "rejected",
            len(group) - len(ok),
            "mismatches",
            sum(not r[7] for r in group),
            "higher CU in successes",
            sum(r[9] > r[8] for r in ok),
        )
    if mismatches or any(r[9] > r[8] for r in rows):
        print("total higher CU", sum(r[9] > r[8] for r in rows))
        for row in mismatches:
            print("DIFF", *row)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
