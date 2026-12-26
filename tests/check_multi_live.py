"""Two live instruments, two backed domains and engine-selected liquidation."""
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_crank as marks
from check_settlement import environment, opening, Transcript

RUST = "2e77b5bd5710efc06761efc002eec40d7d3f0b56c3447e347db9b04076309d10"
UNIT = 1_000_000
BASE = 1190
STEP = 1797
SCALE = 10**12
# Active slots, allocated slots, leg order, debtor quantities, terminal marks, debtor.
CASES = (
    (2, 2, (0, 1), (-225_000_000, 200_000_000), (1_250_000, 750_000), False),
    (2, 2, (1, 0), (200_000_000, -225_000_000), (750_000, 1_250_000), False),
    (2, 4, (0, 1), (-12_500_001, 9_078_907), (1_197_891, 867_211), True),
    (3, 5, (2, 0), (200_000_000, 225_000_000), (780_000, 804_337), False),
    (14, 32, (4, 13), (-225_000_000, -200_000_000), (1_250_000, 1_250_000), True),
    (14, 32, (13, 4), (200_000_000, -225_000_000), (820_000, 1_277_000), False),
    (2, 2, (1, 0), (50_000_000, -400_000_000), (750_000, 1_200_000), False),
    (14, 32, (4, 13), (-90_000_000, -400_000_000), (1_500_000, 1_250_000), True),
)


def pair(v, key, indices):
    data = struct.pack("<BQB", 5, 999, 2)
    data += b"".join(struct.pack("<HB", i, 0) for i in indices)
    return v.Instruction(v.program, data, [v.Meta(v.owner, False, False),
                         v.Meta(v.market, False, True), v.Meta(key, False, True)])


def equal(v, a, b):
    assert a.keys() == b.keys() and all(a[k] == b[k] for k in a if k != v.PAYER)


def checks(v, image, state, ix, key, indices):
    # Local rejection tests only. Never pass mutated bytes into the transcript.
    for account, offset in (
        (key, 644), (key, 8980), (key, 9028),
        (v.market, BASE + STEP * indices[0] + 785),
        (v.market, BASE + STEP * indices[1] + 753),
    ):
        original = state[account]
        bad = v.patch(original, offset, bytes([original.data[offset] ^ 1]))
        receipt = v.execute(image, {**state, account: bad}, [ix], [], 1)
        assert receipt[1] and not receipt[4], (account, offset)
    # Move the credit and reserve together, keeping the market totals unchanged.
    updated = state[v.market]
    for at, size in ((2281, 184), (2649, 97)):
        low = at + indices[1] * STEP
        data = updated.data[low:low + 2 * size]
        updated = v.patch(updated, low, data[size:] + data[:size])
    receipt = v.execute(image, {**state, v.market: updated}, [ix], [], 1)
    assert receipt[1] and not receipt[4]


def histories(v, suite):
    marks.v = v
    both = [v.signer, v.peer]
    value = opening.value

    def quote(q, price):
        return -(-abs(q) * price // UNIT)

    for case, (slots, capacity, indices, sizes, prices, peer) in enumerate(CASES):
        debtor, creditor = (v.portfolio, v.peer_portfolio)
        if peer:
            debtor, creditor = creditor, debtor
        tag = lambda label: ("two live", case, label)
        empty = v.address_data(capacity)
        state = suite.run(tag("setup"), empty, opening.setup(slots, floor=UNIT), both, 0, cpi=3)
        configure = [marks.mark(62, UNIT, i) for i in indices]
        state = suite.run(tag("configure"), state, configure, [v.signer], 0)
        trades = [opening.trade(i, -q if peer else q) for i, q in zip(indices, sizes)]
        opened = suite.run(tag("open"), state, trades, both, 0)
        pushes = [marks.mark(63, p, i) for i, p in zip(indices, prices)]
        start = suite.run(tag("push"), opened, pushes, [v.signer], 1)
        update = pair(v, debtor, indices)
        reverse = pair(v, debtor, indices[::-1])
        release = pair(v, creditor, indices)
        invalid = pair(v, debtor, (indices[0], indices[0]))
        suite.run(tag("duplicate"), start, [invalid], [], 1, success=False)
        suite.run(tag("slot"), start, [pair(v, debtor, (indices[0], slots))], [], 1, success=False)
        refreshed = suite.run(tag("refresh"), start, [update], [], 1)
        equal(v, refreshed, suite.run(tag("reverse"), start, [reverse], [], 1))
        equal(v, refreshed, suite.run(tag("atomic"), opened, [*pushes, update], [v.signer], 1))
        suite.run(tag("late"), opened, [*pushes, update, invalid], [v.signer], 1, success=False)
        assert refreshed[v.vault] == start[v.vault] and refreshed[creditor] == start[creditor]
        before, after = start[debtor].data, refreshed[debtor].data
        assert value(after, 348, 8) == value(after, 9044, 8) == 3
        assert value(after, 9012, 8) == 4 and value(after, 9028, 8) == 2
        market = refreshed[v.market].data
        gains = losses = 0
        for i, q, price in zip(indices, sizes, prices):
            gap = abs(price - UNIT)
            loss = quote(q, gap)
            losses += loss
            gains += abs(q) * gap // UNIT
            at = BASE + STEP * i
            assert value(market, at + 537, 8) == price
            assert value(market, at + 553, 8) == 1
            assert value(market, at + 1467 + 97 * int(q < 0)) == loss * SCALE
            assert value(market, at + 1467 + 97 * int(q > 0)) == 0
        for i in set(range(capacity)) - set(indices):
            at = BASE + STEP * i
            assert market[at:at + STEP] == start[v.market].data[at:at + STEP]
        capital = value(before, 148) - losses
        requirement = sum(quote(q, p) for q, p in zip(sizes, prices))
        assert value(after, 196) == losses and value(market, 893) == losses * SCALE
        assert value(after, 148) == value(after, 8932) == capital
        assert value(after, 8948) == value(after, 8964) == value(after, 8996) == requirement
        assert value(after, 8980) == max(0, requirement - capital)
        assert value(market, 749) == value(market, 781) + value(market, 765) + losses
        received = suite.run(tag("peer"), refreshed, [release], [], 1)
        equal(v, received, suite.run(tag("both"), start, [reverse, release], [], 1))
        assert received[v.vault] == start[v.vault] and received[debtor] == refreshed[debtor]
        winner = received[creditor].data
        assert value(winner, 164) == value(received[v.market].data, 797) == gains
        assert value(winner, 8932) == value(winner, 148) + gains
        assert value(received[v.market].data, 893) == losses * SCALE
        if requirement <= capital:
            continue
        # A separate continuation of the fresh debtor state, before the
        # other portfolio can invalidate this certificate by realizing PnL.
        paid = suite.run(tag("liquidate"), refreshed, [update], [], 1)
        equal(v, paid, suite.run(tag("reverse liquidation"), refreshed, [reverse], [], 1))
        equal(v, paid, suite.run(tag("atomic liquidation"), start, [update, reverse], [], 1))
        suite.run(tag("late liquidation"), start, [update, reverse, invalid], [], 1, success=False)
        assert paid[creditor] == start[creditor] and paid[v.vault] == start[v.vault]
        reduced = paid[debtor].data
        assert reduced[500:644] == after[500:644]
        assert value(reduced, 148) == capital and value(reduced, 196) == losses
        left = value(reduced, 442)
        other = quote(sizes[1], prices[1])
        assert value(reduced, 8964) == quote(left, prices[0]) + other
        at = BASE + STEP * indices[0]
        final = paid[v.market].data
        assert final[BASE:at] == market[BASE:at] and final[at + STEP:] == market[at + STEP:]
        assert value(final, at + 785) == value(final, at + 801) == left
        if capital <= other:
            assert left == 0 and value(reduced, 348, 8) == 2
            assert value(reduced, 8980) == other - capital
            assert value(final, 941, 8) == 3 and value(final, 981, 8) == 3
            side = int(sizes[0] > 0)
            assert final[at + 1009 + side] == 2
            assert value(final, at + 657 + 16 * side) == value(market, at + 593 + 16 * side)
        else:
            assert final[:BASE] == market[:BASE]
            assert 0 < left < abs(sizes[0])
            assert value(reduced, 348, 8) == 3 and value(reduced, 8980) == 0
            assert quote(left, prices[0]) + other <= capital < quote(left + 1, prices[0]) + other
            assert value(final, at + 561 + 16 * int(sizes[0] > 0)) == 10**15 * left // abs(sizes[0])
        if suite.image != v.original:
            checks(v, suite.image, refreshed, update, debtor, indices)


def main():
    from check_economic import recipe
    v, reference_only = environment()
    suite = Transcript(v, recipe, reference_only)
    histories(v, suite)
    suite.finish(RUST, reference_only)


if __name__ == "__main__":
    main()
