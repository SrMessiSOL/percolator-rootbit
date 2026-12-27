"""Public fresh portfolios, including one idle manual observation."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_many_live import BASE, STEP, UNIT, SCALE, equal, marks, observe, opening, setup
from check_settlement import environment, Transcript

FULL = "8761c21f49e4b912f832b69510f6dde93266961f8ef4c8225739d4bb3b6fe84d"
RUST = "71ee6ad06480311326fe03963be60890d9d3a3b2f6e9abf00c717c1f2bdd4224"


def boundaries(v, suite, state):
    # Keep the original single-receipt control, now equal on both images.
    # Two broader, still divergent cases remain outside the common meter.
    cases = (
        ("partial hints", (13, 12, 11, 0), 90_000_009,
         "70b6cf9145fe13f5e34824378e60739dcdbb387de13809a6c691cdccc55f1800", None),
        ("three of four", (13, 12, 11), 90_000_009,
         "f109bea7a65f04916fdcb22abc162c0bfdf74311e6870007c6bcadcfa5d8161c",
         "b5a650c19bf73d3267367acb6960c30b1f7f889b651f1618c9c854a01b40a764"),
        ("two idle", (13, 12, 1, 0), 60_000_003,
         "bc6a62d8437211ef781fb8cb6d5698355691f88556869d75c68b028ed62d56bc",
         "c0548a0b42acaf6df1cc943227ac7fca0b1c2a2cf06ad30836fc29a984674efe"),
    )
    for label, ids, charge, rust, refusal in cases:
        ix = observe(v, v.portfolio, ids)
        for image in (v.original, suite.image):
            if image is None:
                continue
            commits = image == v.original or refusal is None
            control = Transcript(v, lambda: ([], {}), True)
            control.image = image
            after = control.run(label, state, [ix], [], 1, success=commits)
            assert control.digest.hexdigest() == (rust if commits else refusal)
            assert v.read(after[v.portfolio], 196) == (charge if commits else 0)

    if suite.image != v.original:
        # Local guard checks on deliberately inconsistent state. These
        # mutations are outside the public differential histories.
        ix = observe(v, v.portfolio, (13, 12, 11, 0))
        book = state[v.market]
        for i, field in ((0, 537), (0, 553), (0, 593), (0, 785), (10, 537), (10, 1467)):
            at = BASE + STEP * i + field
            bad = v.patch(book, at, bytes([book.data[at] ^ 1]))
            before = {**state, v.market: bad}
            got = v.execute(suite.image, before, [ix], [], 1)
            assert got[1] == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(14))))"
            assert not got[4]
            equal(v, before, got[0])


def partial_hints(v, start, ids, debtor, winner, quantities, prices, run):
    value = opening.value
    n = len(ids)
    for skipped in range(n):
        idle = 0 if skipped == n - 1 else ids[-1] - 1
        hints = ids[:skipped] + (idle,) + ids[skipped+1:]
        ix = observe(v, debtor, hints)
        backward = observe(v, debtor, hints[::-1])
        marked = run(("idle", skipped), start, [ix], ok=skipped != 0)
        reverse = run(("idle reverse", skipped), start, [backward], ok=skipped != 0)
        equal(v, marked, reverse)
        if skipped == 0:
            equal(v, marked, start)
            continue
        if skipped == n - 1:
            duplicate = observe(v, debtor, ids[:-1] + ids[:1])
            rolled = run("idle then duplicate", start, [ix, duplicate], ok=False)
            equal(v, rolled, start)
        assert marked[winner] == start[winner] and marked[v.vault] == start[v.vault]
        market, portfolio = marked[v.market].data, marked[debtor].data
        assert value(market, 981, 8) == value(portfolio, 9028, 8) == n - 1
        assert value(market, 1021, 8) == value(portfolio, 9012, 8) == 2 * (n - 1)
        assert value(portfolio, 348, 8) == value(portfolio, 9044, 8) == (1 << n) - 1
        at = 356 + 144 * skipped
        assert portfolio[at:at+144] == start[debtor].data[at:at+144]
        for i in set(range(32)) - set(hints):
            at = BASE + STEP * i
            assert market[at:at+STEP] == start[v.market].data[at:at+STEP]
        at = BASE + STEP * idle
        expected = bytearray(start[v.market].data[at:at+STEP])
        expected[553:561] = (1).to_bytes(8, "little")
        assert market[at:at+STEP] == expected
        loss = gross = initial = maintenance = 0
        for j, (i, q, p) in enumerate(zip(ids, quantities, prices)):
            price = UNIT if j == skipped else p
            notional = -(-abs(q) * price // UNIT)
            debit = -(-abs(q) * abs(price - UNIT) // UNIT)
            loss += debit
            gross += notional
            initial += max(UNIT + 1, notional * 9000 // 10000)
            maintenance += max(UNIT, notional * 8000 // 10000)
            assert value(market, BASE + STEP * i + 537, 8) == price
            assert value(market, BASE + STEP * i + 1467 + 97 * int(q < 0)) == debit * SCALE
        cash = value(start[debtor].data, 148) - loss
        assert value(portfolio, 148) == value(portfolio, 8932) == cash
        assert value(portfolio, 196) == loss and value(market, 893) == loss * SCALE
        assert value(portfolio, 8948) == initial and value(portfolio, 8964) == maintenance
        assert value(portfolio, 8980) == max(0, maintenance - cash)
        assert value(portfolio, 8996) == gross


def histories(v, suite):
    marks.v = v
    value = opening.value
    both = [v.signer, v.peer]

    def prepare(n):
        # Descending storage order, with the highest instrument always first.
        ids = tuple(reversed(range(14 - n, 14)))
        debtor, winner = (v.portfolio, v.peer_portfolio) if n % 2 == 0 else (v.peer_portfolio, v.portfolio)
        total = 550_000_000 if n in (8, 13) else 480_000_000
        quantities = [(total // n + 11 * i) * (1 if i % 2 else -1) for i in range(n)]
        prices = [1_250_000 if q < 0 else 750_000 for q in quantities]

        def run(label, state, ops, signers=(), slot=1, *, ok=True, cpi=0):
            return suite.run(("variable marks", n, label), state, ops, signers, slot, success=ok, cpi=cpi)

        state = run("init", v.address_data(32), setup(v, 14, 8000, 9000), both, 0, cpi=3)
        state = run("configure", state, [marks.mark(62, UNIT, i) for i in ids], [v.signer], 0)
        orders = [opening.trade(i, q if debtor == v.portfolio else -q) for i, q in zip(ids, quantities)]
        for offset in range(0, n, 2):
            state = run(("trade", offset), state, orders[offset:offset+2], both, 0)
        pushes = [marks.mark(63, p, i) for i, p in zip(ids, prices)]
        start = run("push", state, pushes, [v.signer])
        return start, ids, debtor, winner, quantities, prices, run

    partial = []
    for n in range(4, 15):
        case = prepare(n)
        start, ids, debtor, winner, quantities, prices, run = case
        if n == 4:
            boundaries(v, suite, start)
        if n < 14:
            partial.append(case)
        ix = observe(v, debtor, ids)
        backward = observe(v, debtor, ids[::-1])
        assert len(ix.data) == 10 + 3 * n

        def with_data(data):
            return v.Instruction(v.program, data, ix.accounts)

        duplicate = observe(v, debtor, ids[:-1] + ids[:1])
        for reason, bad in (
            ("duplicate", duplicate),
            ("out of range", observe(v, debtor, ids[:-1] + (14,))),
            ("high byte", observe(v, debtor, ids[:-1] + (256 + ids[-1],))),
            ("feed count", with_data(ix.data[:-1] + b"\x01")),
            ("short", with_data(ix.data[:-1])),
            ("long", with_data(ix.data + b"\x00")),
            ("count", with_data(ix.data[:9] + bytes([n-1]) + ix.data[10:])),
        ):
            run(reason, start, [bad], ok=False)

        marked = run("debit", start, [ix])
        equal(v, marked, run("reverse", start, [backward]))
        run("late duplicate", start, [backward, duplicate], ok=False)
        assert marked[winner] == start[winner] and marked[v.vault] == start[v.vault]
        market, portfolio = marked[v.market].data, marked[debtor].data
        assert value(market, 981, 8) == value(portfolio, 9028, 8) == n
        assert value(market, 1021, 8) == value(portfolio, 9012, 8) == 2 * n
        mask = (1 << n) - 1
        assert value(portfolio, 348, 8) == value(portfolio, 9044, 8) == mask
        loss = gain = 0
        for i, q, p in zip(ids, quantities, prices):
            delta = abs(q) * abs(p - UNIT)
            debit = -(-delta // UNIT)
            loss += debit
            gain += delta // UNIT
            assert value(market, BASE + STEP * i + 1467 + 97 * int(q < 0)) == debit * SCALE
        for i in set(range(32)) - set(ids):
            at = BASE + STEP * i
            assert market[at:at+STEP] == start[v.market].data[at:at+STEP]
        cash = value(start[debtor].data, 148) - loss
        assert value(portfolio, 148) == cash and value(portfolio, 196) == loss
        assert value(market, 893) == loss * SCALE
        assert value(market, 749) == value(market, 781) + value(market, 765) + loss

        # Two continuations of the same public prefix. A peer refresh changes
        # the risk epoch, so liquidation must use the prior certificate.
        peer = run("credit", marked, [observe(v, winner, ids[1:] + ids[:1])])
        assert peer[debtor] == marked[debtor] and peer[v.vault] == marked[v.vault]
        assert value(peer[winner].data, 164) == value(peer[v.market].data, 797) == gain
        assert value(peer[winner].data, 9028, 8) == 2 * n
        reduced = run("liquidate", marked, [backward])
        assert reduced[winner] == marked[winner] and reduced[v.vault] == marked[v.vault]
        after = reduced[debtor].data
        left = value(after, 442)
        assert left < abs(quantities[0]) and bool(left) == (n not in (8, 13))
        assert after[500:2660] == portfolio[500:2660]
        assert value(after, 348, 8) == value(after, 9044, 8) == mask - int(not left)
        assert v.read(reduced[v.market], 941) == 2 * n - int(not left)
        at = BASE + STEP * ids[0]
        final = reduced[v.market].data
        assert final[BASE:at] == market[BASE:at] and final[at+STEP:] == market[at+STEP:]
        assert value(final, at + 785) == value(final, at + 801) == left

        def maintenance(first):
            notionals = [-(-abs(q) * p // UNIT) for q, p in zip((first, *quantities[1:]), prices) if q]
            return sum(max(UNIT, amount * 8000 // 10000) for amount in notionals)

        assert maintenance(left + 1) > cash
        assert not left or maintenance(left) <= cash
        assert value(after, 8964) == maintenance(left)
        assert value(after, 8980) == max(0, maintenance(left) - cash)

    # Append the new cases only after checking the original 217 receipts.
    assert suite.digest.hexdigest() == FULL
    partial.append(prepare(3))
    for case in partial:
        partial_hints(v, *case)


def main():
    from check_economic import recipe
    v, reference_only = environment()
    suite = Transcript(v, recipe, reference_only)
    histories(v, suite)
    suite.finish(RUST, reference_only)
    if reference_only:
        assert suite.digest.hexdigest() == RUST


if __name__ == "__main__":
    main()
