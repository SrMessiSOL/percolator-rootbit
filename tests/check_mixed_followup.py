"""Mixed collateral and funding after a first refresh, in one economic image."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_crank as marks
import check_mixed_flows as mixed
from check_multi_live import BASE, STEP, UNIT, equal, pair
from check_settlement import environment, opening, Transcript

INITIAL = "39c4f472ee196cd92f5f603d89951fd7529910944cd87c8c7a30a08c8bb1c9ad"
RUST = "191ea75175df808e870f4a4579c5ab5a5e292b5a29bf854754ba14b6959b0c60"
# Physical asset order, signed target sizes, published prices, move bps,
# funding cap in ppb, individual publication slots and peer as debtor.
CASES = (
    mixed.CASES[10],
    ((0, 1), (200_000_000, -225_000_000), (1_200_000, 1_500_000), 100, 10000, (0, 0), False),
    ((13, 4), (-201_000_099, -222_100_001), (1_490_011, 888_777), 114, 8101, (0, 0), True),
    ((4, 13), (225_000_000, 200_000_000), (500_000, 1_500_000), 100, 10000, (0, 0), False),
    ((0, 2), (-225_000_000, 200_000_000), (1_250_000, 1_200_000), 10000, 0, (1, 1), False),
    ((0, 1), (100_000_000, -350_000_000), (1_010_000, 1_500_000), 100, 10000, (1, 0), False),
    ((1, 0), (-100_000_000, -350_000_000), (990_000, 1_500_000), 100, 10000, (1, 0), True),
    ((4, 13), (100_000_000, -350_000_000), (1_200_000, 1_500_000), 10000, 0, (1, 1), False),
    ((13, 4), (-100_000_981, -351_107_515), (989_900, 1_610_371), 101, 9911, (1, 0), False),
    ((1, 2), (150_000_000, -340_000_000), (1_016_700, 1_657_416), 167, 2345, (1, 0), True),
)
# Below, at and above the premium clamp. The second column is the
# expected number of liquidation instructions after the mixed refresh.
GAPS = (
    (((0, 1), (5_000_000, -490_000_000), (1_005_000, 1_010_001), 100, 10000, (1, 0), False), 2),
    (((1, 0), (-5_000_001, -489_000_202), (991_124, 1_010_009), 100, 10000, (1, 0), True), 2),
    (((13, 4), (8_000_090, -480_000_911), (1_000_010, 1_055_011), 550, 10000, (1, 0), False), 2),
    (((4, 13), (180_000_000, 310_000_000), (939_994, 1_060_005), 600, 10000, (0, 0), False), 1),
    (((2, 1), (180_000_003, 310_000_971), (939_991, 1_046_100), 600, 10000, (0, 0), True), 1),
    (((0, 1), (-290_005_113, -194_341_119), (1_060_003, 939_999), 600, 10000, (0, 0), False), 1),
    (((0, 1), (20_000_000, -460_000_000), (1_005_000, 1_100_011), 1000, 10000, (1, 0), False), 2),
    (((2, 1), (-20_000_000, -460_000_000), (995_000, 1_100_010), 1000, 10000, (1, 0), True), 2),
)


def reduction(v, before, after, key, case, j):
    # Rebuild the complete expected account images from pre-state. Prove
    # maximal retained quantity by forward pricing it and its successor.
    indices, sizes, prices, move, *_ = case
    value, put = opening.value, opening.put
    market, portfolio = bytearray(before[v.market].data), bytearray(before[key].data)
    assert value(portfolio, 8980) > 0
    assert value(portfolio, 348, 8) == 3 - j
    cash = value(portfolio, 148)
    leg, book = 356 + 144 * j, BASE + STEP * indices[j]
    q = sizes[j]
    side = int(q < 0)

    def cost(i, amount):
        step = UNIT * move // 10000
        price = min(UNIT + step, max(UNIT - step, prices[i]))
        signed = -amount if sizes[i] < 0 else amount
        return -(-amount * price // UNIT) - min(0, signed * (prices[i] - price)) // UNIT

    reserved = cost(1, abs(sizes[1])) if j == 0 else 0
    assert value(portfolio, 8964) == reserved + cost(j, abs(q))
    left = value(after[key].data, leg + 86)
    assert 0 <= left < abs(q)
    for offset in (785, 801):
        put(market, book + offset, left)
    if cash <= reserved:
        assert j == 0 and left == 0
        portfolio[leg:leg+144] = bytes(144)
        put(portfolio, leg + 30, mixed.BASIS)
        for offset in (348, 9044):
            put(portfolio, offset, 2, 8)
        for offset in (865, 881):
            put(market, book + offset, 0)
        put(market, 941, 3, 8)
        put(market, book + 817 + 8 * side, 0, 8)
        opposite = 1 - side
        prior = book + 593 + 16 * opposite
        market[prior+64:prior+80] = market[prior:prior+16]
        put(market, prior, 0)
        put(market, book + 993 + 8 * opposite, 1, 8)
        market[book + 1009 + opposite] = 2
        risk = value(market, 981, 8) + 1
        put(market, 981, risk, 8)
        put(portfolio, 9028, risk, 8)
    else:
        assert left and reserved + cost(j, left) <= cash < reserved + cost(j, left + 1)
        put(portfolio, leg + 14, -left if side else left)
        put(portfolio, leg + 86, left)
        put(market, book + 865 + side * 16, left)
        put(market, book + 561 + (1 - side) * 16, mixed.BASIS * left // abs(q))
    gross = reserved + cost(j, left)
    for offset in (8948, 8964, 8996):
        put(portfolio, offset, gross)
    put(portfolio, 8980, max(0, gross - cash))
    for k, data in ((v.market, market), (key, portfolio)):
        assert after[k] == v.patch(before[k], 0, bytes(data)), (j, k)
    assert all(after[k] == before[k] for k in before if k not in (v.market, key, v.PAYER))


def histories(v, suite):
    marks.v = v
    both = [v.signer, v.peer]
    original = [(case, 1 + int(i >= 5)) for i, case in enumerate(CASES)]
    for n, (case, rounds) in enumerate((*original, *GAPS)):
        if n == len(original):
            assert suite.digest.hexdigest() == INITIAL
        indices, sizes, prices, move, cap, published, peer = case
        key = v.peer_portfolio if peer else v.portfolio
        slots = max(indices) + 1
        initial = v.address_data(32 if slots == 14 else slots)

        def run(label, state, ops, signers=(), slot=1, *, ok=True, cpi=0):
            return suite.run(("mixed follow-up", n, label), state, ops, signers, slot, success=ok, cpi=cpi)

        setup = opening.setup(slots, floor=UNIT)
        msg = bytearray(setup[0].data)
        opening.put(msg, 131, move, 8)
        opening.put(msg, 147, cap, 8)
        setup[0] = v.instruction(bytes(msg), [v.market], [v.mint])
        state = run("setup", initial, setup, both, 0, cpi=3)
        state = run("configure", state, [marks.mark(62, UNIT, i) for i in indices], [v.signer], 0)
        state = run("trade", state, [opening.trade(i, -q if peer else q) for i, q in zip(indices, sizes)], both, 0)
        pushes = [marks.mark(63, price, i) for i, price in zip(indices, prices)]
        start = run("publish", state, pushes, [v.signer], min(published))
        if max(published) != min(published):
            start = run("republish", start, [pushes[published.index(1)]], [v.signer])
        update, reverse = (pair(v, key, ix) for ix in (indices, indices[::-1]))
        invalid = pair(v, key, (indices[0], indices[0]))
        current = run("refresh", start, [update])
        mixed.verify(v, start, current, case)
        sequence = [update]
        for j in range(rounds):
            next_state = run(("liquidate", j), current, [reverse])
            reduction(v, current, next_state, key, case, j)
            equal(v, next_state, run(("hint order", j), current, [update]))
            equal(v, current, run(("late error", j), current, [reverse, invalid], ok=False))
            if suite.image != v.original:
                # Independent controls stay out of the public receipt count.
                for account, offset in ((key, 244), (key, 292), (key, 418 + j * 144),
                                        (v.market, 1029), (v.market, BASE + STEP * indices[j] + 625),
                                        (v.market, BASE + STEP * indices[0] + 1009)):
                    old = current[account]
                    bad = v.patch(old, offset, bytes([old.data[offset] ^ 1]))
                    altered = {**current, account: bad}
                    got = v.execute(suite.image, altered, [update], [], 1)
                    assert got[1] and not got[4], (n, j, offset)
                    equal(v, got[0], altered)
            sequence.append(reverse)
            current = next_state
        assert opening.value(current[key].data, 8980) == 0
        equal(v, current, run("healthy", current, [update, reverse]))
        equal(v, current, run("atomic", start, sequence))
        equal(v, start, run("rollback", start, [*sequence, invalid], ok=False))


if __name__ == "__main__":
    from check_economic import recipe
    v, reference_only = environment()
    suite = Transcript(v, recipe, reference_only)
    histories(v, suite)
    suite.finish(RUST, reference_only)
