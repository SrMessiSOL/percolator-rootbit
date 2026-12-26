"""Opposite signed flows with two fresh positions and one paired observation."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_crank as marks
from check_multi_live import BASE, STEP, UNIT, SCALE, equal, pair
from check_settlement import environment, opening, Transcript

RUST = "e1ece1885a5dd1e6b5ab3d5c9eabdb34617503ef4a95958d4d349d6c5e79d8f8"
BASIS = 10**15
# Physical order, signed target quantities, marks, movement bps, rate ppb,
# publication slot of each mark and whether the target is the peer.
CASES = (
    ((0, 1), (100_000_000, 200_000_000), (800_000, 1_200_000), 10000, 0, (1, 1), False),
    ((1, 0), (200_000_000, 100_000_000), (1_200_000, 800_000), 10000, 0, (1, 1), False),
    ((0, 2), (-12_500_001, -9_078_907), (1_197_891, 867_211), 105, 10000, (0, 0), True),
    ((2, 0), (-9_078_907, -12_500_001), (867_211, 1_197_891), 105, 10000, (0, 0), True),
    ((13, 4), (21_556_741, 33_332_331), (830_901, 1_210_101), 150, 1000, (0, 0), False),
    ((4, 13), (33_332_331, 21_556_741), (1_210_101, 830_901), 150, 1000, (0, 0), False),
    ((2, 0), (-12_500_001, 9_078_907), (1_197_891, 1_167_211), 105, 10000, (0, 1), True),
    ((0, 2), (-12_500_001, 9_078_907), (897_891, 867_211), 105, 10000, (1, 0), False),
    ((2, 0), (-12_500_001, -9_078_907), (1_197_891, 867_211), 105, 10000, (1, 1), True),
    ((1, 0), (12_500_001, 9_078_907), (1_197_891, 867_211), 105, 1, (0, 0), False),
    ((1, 0), (-225_000_000, 200_000_000), (1_500_000, 1_200_000), 100, 10000, (0, 0), True),
    ((0, 1), (-100_909_011, 100_999_729), (697_231, 850_001), 117, 7141, (0, 0), False),
)


def signed(data, offset):
    return int.from_bytes(data[offset:offset + 16], "little", signed=True)


def verify(v, before, after, case):
    indices, sizes, prices, move, cap, published, peer = case
    key, other = (v.peer_portfolio, v.portfolio) if peer else (v.portfolio, v.peer_portfolio)
    assert before[other] == after[other] and before[v.vault] == after[v.vault]
    m, p = after[v.market].data, after[key].data
    value = opening.value
    flows = []
    payments = [0] * 4
    gross = epochs = 0
    for j, (i, q, raw, slot) in enumerate(zip(indices, sizes, prices, published)):
        # Independent signed arithmetic. Python // floors even negative values.
        step = UNIT * move // 10_000
        delta = max(-step, min(step, raw - UNIT))
        effective = UNIT + delta
        lag = raw - effective
        rate = min(cap, abs(lag) * 10**9 // effective) if slot == 0 else 0
        epochs += int(rate != 0)
        funding = -((rate if lag > 0 else -rate) * effective // 10**9)
        paid = q * funding // UNIT
        payments[2 * int(q < 0) + int(paid > 0)] += abs(paid)
        flows.append(q * delta // UNIT + paid)
        gross += -(-abs(q) * effective // UNIT) - (min(0, q * lag) // UNIT)
        book, leg = BASE + i * STEP, 356 + 144 * j
        assert value(m, book + 529, 8) == raw
        assert value(m, book + 537, 8) == value(m, book + 545, 8) == effective
        assert value(m, book + 553, 8) == 1
        for offset, size in ((593, delta), (625, funding)):
            assert signed(m, book + offset) == -signed(m, book + offset + 16) == size * BASIS
        assert signed(p, leg + 46) == signed(m, book + 593 + 16 * int(q < 0))
        assert signed(p, leg + 62) == signed(m, book + 625 + 16 * int(q < 0))
        assert p[leg:leg + 46] == before[key].data[leg:leg + 46]
        assert p[leg + 78:leg + 144] == before[key].data[leg + 78:leg + 144]

    assert flows[0] * flows[1] < 0
    loss = -min(flows)
    # A later debit clears the earlier unsupported claim regardless of size.
    face = max(0, flows[1])
    risk = 2 + int(flows[0] > 0)
    capital = value(before[key].data, 148) - loss
    assert signed(p, 164) == value(m, 797) == value(m, 829) == face
    assert value(m, 813) == value(m, 877) == face * SCALE
    assert value(p, 196) == loss and value(m, 893) == loss * SCALE
    assert value(m, 749) == value(m, 781) + value(m, 765) + loss
    assert value(p, 148) == signed(p, 8932) == capital
    assert value(p, 8948) == value(p, 8964) == value(p, 8996) == gross
    assert value(p, 8980) == max(0, gross - capital)
    assert value(m, 1021, 8) == value(p, 9012, 8) == 4
    assert value(m, 1029, 8) == value(p, 9020, 8) == epochs
    assert value(m, 981, 8) == value(p, 9028, 8) == risk
    assert [value(p, 244 + 16 * k) for k in range(4)] == payments
    for i, raw, flow in zip(indices, prices, flows):
        book = BASE + i * STEP
        side = int(raw > UNIT)
        credit = book + 1091 + side * 184
        backed = max(0, -flow) * SCALE
        claim = face * SCALE if flow > 0 else 0
        assert value(m, credit) == value(m, credit + 16) == claim
        assert value(m, credit + 32) == value(m, book + 1467 + side * 97) == backed
        assert value(m, credit + 160) == (0 if claim else SCALE)
        assert value(m, credit + 176, 8) == (1 if backed or claim else 2)
        if claim:
            assert value(p, 2660, 4) == 2 * i + side
            assert value(p, 2664, 8) == i + 1 and value(p, 2672) == claim
    assert not any(p[2688 if face else 2660:8932])
    for i in set(range((len(m) - BASE) // STEP)) - set(indices):
        at = BASE + i * STEP
        assert m[at:at + STEP] == before[v.market].data[at:at + STEP]
    return tuple(bool(x) for x in payments)


def histories(v, suite):
    marks.v = v
    both = [v.signer, v.peer]
    observed = set()
    for n, case in enumerate(CASES):
        indices, sizes, prices, move, cap, published, peer = case
        tag = lambda label: ("mixed", n, label)
        slots = 1 + max(indices)
        key = v.peer_portfolio if peer else v.portfolio
        initial = v.address_data(32 if slots == 14 else slots)
        ops = opening.setup(slots, floor=UNIT)
        msg = bytearray(ops[0].data)
        opening.put(msg, 131, move, 8)
        opening.put(msg, 147, cap, 8)
        ops[0] = v.instruction(bytes(msg), [v.market], [v.mint])
        state = suite.run(tag("setup"), initial, ops, both, 0, cpi=3)
        configure = [marks.mark(62, UNIT, i) for i in indices]
        state = suite.run(tag("configure"), state, configure, [v.signer], 0)
        trades = [opening.trade(i, -q if peer else q) for i, q in zip(indices, sizes)]
        opened = suite.run(tag("open"), state, trades, both, 0)
        pushes = [marks.mark(63, price, i) for i, price in zip(indices, prices)]
        start = suite.run(tag("publish"), opened, pushes, [v.signer], min(published))
        if min(published) != max(published):
            newer = pushes[published.index(1)]
            start = suite.run(tag("republish"), start, [newer], [v.signer], 1)
        update = pair(v, key, indices)
        reverse = pair(v, key, indices[::-1])
        invalid = pair(v, key, (indices[0], indices[0]))
        suite.run(tag("duplicate"), start, [invalid], [], 1, success=False)
        suite.run(tag("outside"), start, [pair(v, key, (indices[0], slots))], [], 1, success=False)
        refreshed = suite.run(tag("refresh"), start, [update], [], 1)
        equal(v, refreshed, suite.run(tag("reverse"), start, [reverse], [], 1))
        late = suite.run(tag("late"), start, [reverse, invalid], [], 1, success=False)
        equal(v, late, start)
        observed.add(verify(v, start, refreshed, case))
        if suite.image != v.original:
            # Local control mutations are excluded from the reference transcript.
            for account, offset in ((key, 244), (key, 562), (v.market, 1029),
                                    (v.market, BASE + indices[1] * STEP + 625)):
                old = start[account]
                bad = v.patch(old, offset, bytes([old.data[offset] ^ 1]))
                modified = {**start, account: bad}
                receipt = v.execute(suite.image, modified, [update], [], 1)
                assert receipt[1] and not receipt[4]
                equal(v, receipt[0], modified)
    assert {(True, True, False, False), (False, False, True, True),
            (True, False, False, True), (False, True, True, False), (False,) * 4} <= observed


def main():
    from check_economic import recipe
    v, reference_only = environment()
    suite = Transcript(v, recipe, reference_only)
    histories(v, suite)
    suite.finish(RUST, reference_only)


if __name__ == "__main__":
    main()
