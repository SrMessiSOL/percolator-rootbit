"""Three simultaneous positions from public histories in one image."""
from itertools import permutations
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_crank as marks
from check_multi_live import BASE, STEP, UNIT, SCALE, equal
from check_settlement import environment, opening, Transcript

RUST = "b623aae328e0d64803a3399d9eab83d7c88403340660c3ebc544e89187692eff"
# Active slots, capacity, order, debtor quantities, terminal marks, MM, IM, debtor.
CASES = (
    (3, 3, (2, 1, 0), (-150_000_000, 150_000_000, -150_000_000),
     (1_250_000, 750_000, 1_250_000), 10000, 10000, False),
    (3, 5, (0, 2, 1), (-160_000_011, 160_089_876, -160_123_432),
     (1_254_001, 704_322, 1_260_001), 8000, 9000, True),
    (14, 32, (13, 4, 3), (-160_000_011, 160_089_876, -160_123_432),
     (1_254_001, 704_322, 1_260_001), 7143, 8671, False),
    (14, 32, (3, 0, 13), (160_000_000, -165_000_000, -165_000_000),
     (750_000, 1_250_000, 1_250_000), 8000, 9000, True),
    (3, 3, (1, 2, 0), (50_000_000, -240_000_000, -220_000_000),
     (750_000, 1_250_000, 1_250_000), 8000, 9000, False),
    # Positive cash after reserving the last two legs, below the MM floor.
    (3, 3, (0, 1, 2), (-1_000_000, -200_000_000, -198_500_000),
     (1_250_000, 1_250_000, 1_250_000), 8000, 9000, True),
)


def setup(v, slots, mm, im):
    ops = opening.setup(slots, floor=UNIT)
    data = bytearray(ops[0].data)
    for offset, amount in ((59, mm), (67, im), (131, 3000)):
        opening.put(data, offset, amount, 8)
    ops[0] = v.instruction(bytes(data), [v.market], [v.mint])
    return ops


def observe(v, target, assets):
    data = struct.pack("<BQB", 5, 999, len(assets))
    data += b"".join(struct.pack("<HB", i, 0) for i in assets)
    return v.Instruction(v.program, data, [v.Meta(v.owner, False, False),
                         v.Meta(v.market, False, True), v.Meta(target, False, True)])


def controls(v, image, state, ix, debtor, indices):
    # Outside the transcript, test local refusal of inconsistent certificates,
    # a non-empty spare leg and misplaced backing on the third instrument.
    for key, offset in [(debtor, i) for i in (788, 8948, 8964, 8980, 9028)] + [
            (v.market, BASE + STEP * indices[2] + 785),
            (v.market, BASE + STEP * indices[2] + 1467)]:
        original = state[key]
        altered = v.patch(original, offset, bytes([original.data[offset] ^ 1]))
        before = {**state, key: altered}
        result = v.execute(image, before, [ix], [], 1)
        assert result[1] == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(14))))", (key, offset)
        assert not result[4]
        equal(v, result[0], before)


def histories(v, suite):
    marks.v = v
    both = [v.signer, v.peer]
    value = opening.value

    def quote(q, p):
        return -(-abs(q) * p // UNIT)

    for case, (slots, capacity, ids, sizes, prices, mm, im, peer) in enumerate(CASES):
        tag = lambda label: ("three live", case, label)
        debtor, winner = v.portfolio, v.peer_portfolio
        if peer:
            debtor, winner = winner, debtor
        state = suite.run(tag("setup"), v.address_data(capacity), setup(v, slots, mm, im), both, 0, cpi=3)
        books = [marks.mark(62, UNIT, i) for i in ids]
        configured = suite.run(tag("configure"), state, books, [v.signer], 0)
        trades = [opening.trade(i, -q if peer else q) for i, q in zip(ids, sizes)]
        opened = suite.run(tag("open"), configured, trades, both, 0)
        pushes = [marks.mark(63, p, i) for i, p in zip(ids, prices)]
        start = suite.run(tag("push"), opened, pushes, [v.signer], 1)
        refresh = observe(v, debtor, ids)
        reverse = observe(v, debtor, ids[::-1])
        invalid = observe(v, debtor, (*ids[:2], ids[0]))
        suite.run(tag("duplicate"), start, [invalid], [], 1, success=False)
        bad = observe(v, debtor, (*ids[:2], slots))
        suite.run(tag("outside"), start, [bad], [], 1, success=False)
        marked = suite.run(tag("loss"), start, [refresh], [], 1)
        for order in permutations(ids):
            if order != ids:
                test = observe(v, debtor, order)
                equal(v, marked, suite.run(tag(order), start, [test], [], 1))
        equal(v, marked, suite.run(tag("atomic"), opened, [*pushes, reverse], [v.signer], 1))
        suite.run(tag("late"), opened, [*pushes, refresh, invalid], [v.signer], 1, success=False)

        def requirements(qty):
            values = [quote(q, p) for q, p in zip((qty, *sizes[1:]), prices) if q]
            return (sum(max(UNIT + 1, x * im // 10000) for x in values),
                    sum(max(UNIT, x * mm // 10000) for x in values), sum(values))

        def certificate(data, quantity, capital, bitmap=7):
            initial, maintenance, gross = requirements(quantity)
            assert value(data, 348, 8) == value(data, 9044, 8) == bitmap
            assert value(data, 9012, 8) == 6
            assert value(data, 8932) == capital
            assert value(data, 8948) == initial and value(data, 8964) == maintenance
            assert value(data, 8996) == gross and value(data, 8980) == max(0, maintenance - capital)

        assert marked[winner] == start[winner] and marked[v.vault] == start[v.vault]
        market = marked[v.market].data
        losses = gains = 0
        for i, q, p in zip(ids, sizes, prices):
            at = BASE + STEP * i
            gap = abs(p - UNIT)
            loss = quote(q, gap)
            losses += loss
            gains += abs(q) * gap // UNIT
            assert value(market, at + 537, 8) == p
            assert value(market, at + 1467 + 97 * int(q < 0)) == loss * SCALE
            assert value(market, at + 1467 + 97 * int(q > 0)) == 0
        for i in set(range(capacity)) - set(ids):
            at = BASE + STEP * i
            assert market[at:at + STEP] == start[v.market].data[at:at + STEP]
        assert value(market, 893) == losses * SCALE
        assert value(market, 749) == value(market, 781) + value(market, 765) + losses
        cash = value(start[debtor].data, 148) - losses
        debit = marked[debtor].data
        assert value(debit, 148) == cash and value(debit, 196) == losses
        assert value(debit, 9028, 8) == 3
        certificate(debit, sizes[0], cash)
        credit = observe(v, winner, ids[1:] + ids[:1])
        received = suite.run(tag("credit"), marked, [credit], [], 1)
        equal(v, received, suite.run(tag("both"), start, [reverse, credit], [], 1))
        assert received[v.vault] == start[v.vault] and received[debtor] == marked[debtor]
        peer_data = received[winner].data
        assert value(peer_data, 164) == value(received[v.market].data, 797) == gains
        assert value(peer_data, 9028, 8) == 6
        certificate(peer_data, sizes[0], value(peer_data, 148) + gains)
        # Independent continuation before the winner invalidates the certificate.
        paid = suite.run(tag("repeat"), marked, [reverse], [], 1)
        equal(v, paid, suite.run(tag("atomic repeat"), start, [reverse, refresh], [], 1))
        suite.run(tag("late repeat"), start, [refresh, reverse, invalid], [], 1, success=False)
        if suite.image != v.original:
            controls(v, suite.image, marked, refresh, debtor, ids)
        if requirements(sizes[0])[1] <= cash:
            equal(v, paid, marked)
            continue
        assert paid[winner] == marked[winner] and paid[v.vault] == marked[v.vault]
        reduced = paid[debtor].data
        assert reduced[500:788] == debit[500:788]
        assert value(reduced, 148) == cash and value(reduced, 196) == losses
        left = value(reduced, 442)
        certificate(reduced, left, cash, 7 if left else 6)
        at = BASE + STEP * ids[0]
        final = paid[v.market].data
        assert final[BASE:at] == market[BASE:at] and final[at + STEP:] == market[at + STEP:]
        assert value(final, at + 785) == value(final, at + 801) == left
        # Independent maximality check without the compiler input's inverse formula.
        assert left < abs(sizes[0]) and requirements(left + 1)[1] > cash
        if left:
            assert requirements(left)[1] <= cash and final[:BASE] == market[:BASE]
            assert value(final, at + 561 + 16 * int(sizes[0] > 0)) == 10**15 * left // abs(sizes[0])
        else:
            assert value(final, 941, 8) == 5 and value(final, 981, 8) == 4
            assert value(reduced, 9028, 8) == 4
            assert final[at + 1009 + int(sizes[0] > 0)] == 2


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
