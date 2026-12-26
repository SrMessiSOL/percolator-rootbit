"""Differential one-instrument liquidation, including expiry on separate ledger inputs."""
from pathlib import Path
import json
from random import Random
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_crank as marks
from check_settlement import ERRORS, Transcript, environment, opening, source

STATES = HERE / "distress_states.json"
REFERENCE = "12242efbd938f5db4a761947ff7e3c0ee0a64e56757b9e3809b926aaa42bf6e1"
EXPIRY = "09a66c9f8ceeb2333902ffdd2b3b8323eb7a5e710e2ca5f968e7ee2709ff45bf"
BASE = 1190
value = opening.value


def recipe():
    entries = [(5, source(HERE.parent / "src" / "distress_v16.root"))]
    return entries, dict(outline=True, decode_first=True, allow_extra_accounts=True,
                         errors={**ERRORS, "custom.46": 19, "custom.47": 23, "custom.48": 17,
                                 "custom.51": "InvalidInstructionData"})


# Positive quantities go long. Both sides have 500,000,000 atoms before trading.
# Each tuple specifies quantity, authenticated marks, maintenance and initial bps,
# allowed move, liquidation bps, fee cap, residual chunk and absolute MM floor.
CASES = {
    "healthy": (-450_000_000, [1_100_000], 8500, 10000, 7000, 0, 0, 10**16, 10**6),
    "full-long": (250_000_000, [500_000], 10000, 10000, 6000, 25, 77777, 10**16, 375_000_000),
    "full-short": (-250_000_000, [1_500_000], 10000, 10000, 6000, 25, 10**9, 10**16, 375_000_000),
    "partial-short": (-450_000_000, [1_250_000], 10000, 10000, 6000, 25, 10**9, 10**16, 10**6),
    "partial-cap": (-450_000_000, [1_250_000], 8000, 10000, 6000, 25, 77777, 10**16, 10**6),
    "partial-long": (800_000_000, [700_000], 5000, 6000, 4000, 25, 10**9, 10**16, 10**6),
    "partial-round": (-450_000_003, [1_223_456], 9000, 10000, 6000, 25, 10**9, 10**16, 10**6),
    "drain": (-490_000_000, [1_990_000], 10000, 10000, 9900, 0, 0, 10**16, 10**6),
    "insured-short": (-450_000_000, [1_650_000, 2_109_500], 10000, 10000, 7000, 25, 10**9, 10**16, 10**6),
    "insured-long": (800_000_000, [700_000, 480_000, 377_000], 5000, 6000, 4000, 25, 10**9, 10**16, 10**6),
    "booked-short": (-450_000_000, [1_650_000, 2_400_000], 10000, 10000, 7000, 0, 0, 129_950_000, 10**6),
    "booked-long": (800_000_000, [700_000, 480_000, 360_000], 5000, 6000, 4000, 25, 10**9, 10**16, 10**6),
    "capacity": (-450_000_000, [1_650_000, 2_400_000], 10000, 10000, 7000, 0, 0, 129_949_999, 10**6),
}


def crank(v, reported=0, caller=None):
    return v.instruction(struct.pack("<BQB", 5, reported, 0), [v.market, v.portfolio],
                         signed=[caller or v.owner])


def history(v, spec):
    size, prices, mm, im, move, fee, cap, chunk, floor = spec
    marks.v = v
    state = v.address_data(1)
    state[marks.THIRD] = state[v.portfolio]
    ops = opening.setup(1)
    msg = bytearray(v.init_message(1, 30, floor=floor, margin=mm, move=move, fee=fee, cap=cap))
    opening.put(msg, 67, im, 8)
    opening.put(msg, len(msg) - 32, chunk)
    ops[0] = v.instruction(bytes(msg), [v.market], [v.mint])
    ops.append(v.instruction(b"\x01", [v.market, marks.THIRD]))
    steps = [(ops, [v.signer, v.peer], 0), ([marks.mark(62, 1_000_000, hint=0)], [v.signer], 0),
             ([opening.trade(0, size)], [v.signer, v.peer], 0)]
    for i, price in enumerate(prices, 1):
        # Accrue intermediate prices against an unrelated, empty target.
        target = v.portfolio if i == len(prices) else marks.THIRD
        steps += [([marks.mark(63, price, hint=i)], [v.signer], i),
                  ([marks.crank(target=target, hint=i)], [], i)]
    return state, steps


def generate(v, spec):
    state, steps = history(v, spec)
    for group, signers, slot in steps:
        state, err, *_ = v.execute(v.original, state, group, signers, slot)
        assert err is None, (spec, slot, err)
    return state


def ledger(v, state):
    # Isolate an outstanding first close with matching domain barrier. The
    # ordinary one-chunk guard prevents generating this via a failed crank.
    changed = state.copy()
    m, p = state[v.market], state[v.portfolio]
    side = 1 - p.data[369]
    debt = value(p.data, 8980)
    slot = value(m.data, 1045, 8)
    for at, n, width in [(9057, 1, 1), (9060, 1, 8), (9072, 1, 8), (9080, side, 1),
                         (9081, debt, 16), (9097, slot, 8), (9105, slot + 1, 8), (9225, debt, 16)]:
        p = v.patch(p, at, v.number(n, width))
    changed[v.portfolio] = p
    changed[v.market] = v.patch(m, BASE + 1075 + 8 * side, v.number(1, 8))
    return changed


def verify(v, name, before, after):
    size, prices, mm, im, _, rate, cap, chunk, floor = CASES[name]
    n = abs(size)
    side = int(size < 0)
    opposite = 1 - side
    m, u = (s[v.market].data for s in (before, after))
    p, q = (s[v.portfolio].data for s in (before, after))
    assert after[v.peer_portfolio] == before[v.peer_portfolio]
    assert after[marks.THIRD] == before[marks.THIRD]
    assert after[v.vault] == before[v.vault]
    assert value(m, 749) == value(u, 749) == v.read(after[v.vault], 64)
    assert value(q, 196) == value(p, 196)
    if name == "healthy":
        assert p == q and m == u and value(p, 8980) == 0
        return
    assert value(p, 8980) > 0
    assert value(q, 8980) == 0 and q[9052] == 1
    left = value(q, 442)
    assert value(u, BASE + 785) == value(u, BASE + 801) == left < n
    debt = max(0, -int.from_bytes(p[164:180], "little", signed=True))
    draw = min(debt, value(m, BASE + 1011 + 16 * opposite))

    def quoted(amount):
        return -(-amount * prices[-1] // 1_000_000)

    def charged(amount):
        return min(cap, -(-quoted(amount) * rate // 10000), value(p, 148))

    paid = charged(n - left)
    assert value(p, 148) - value(q, 148) == paid == value(m, 781) - value(u, 781)
    assert value(u, 765) - value(m, 765) == paid - draw
    assert value(u, 925) == value(u, 765)
    assert value(u, 749) == value(u, 781) + value(u, 765) + value(p, 196) + draw
    assert value(u, 781) == value(q, 148) + value(after[v.peer_portfolio].data, 148)
    assert value(u, BASE + 1011) + value(u, BASE + 1027) == value(u, 925) + draw
    if name.startswith("partial") or name == "drain":
        assert 0 < left < n
        assert int.from_bytes(q[370:386], "little", signed=True) == (1 - 2 * side) * left
        assert value(q, 8996) == quoted(left)
        assert value(q, 8948) == max(floor + 1, quoted(left) * im // 10000)
        assert value(q, 8964) == max(floor, quoted(left) * mm // 10000) <= value(q, 148)
        # Closing one less unit must miss the maintenance requirement.
        smaller = max(floor, quoted(left + 1) * mm // 10000)
        assert smaller + charged(n - left - 1) > value(p, 148)
        factor = left * 10**15 // n
        assert value(u, BASE + 561 + 16 * opposite) == factor
        assert u[BASE + 1009 + opposite] == int(factor < 10**14)
        assert value(u, BASE + 865 + 16 * opposite) == n
        assert value(u, BASE + 865 + 16 * side) == left
        assert value(u, 941, 8) == 2
    else:
        assert left == value(q, 348, 8) == value(q, 9044, 8) == 0
        assert u[BASE + 1009 + opposite] == 2 and value(u, 941, 8) == 1
        assert value(u, 981, 8) == value(m, 981, 8) + 1
    if debt:
        assert q[9057:9060] == b"\x01\x01\x00" and q[9080] == opposite
        assert value(q, 164) == value(u, 973, 8) == 0 and u[1053] == 1
        assert value(q, 9081) == debt == value(q, 9145) + value(q, 9161)
        assert value(q, 9145) == draw == value(u, BASE + 1043 + 16 * opposite)
        assert value(q, 9225) == 0 and debt - draw <= chunk
        assert (debt > draw) == name.startswith("booked")
        b, dust = divmod((debt - draw) * 10**21, n)
        assert value(u, BASE + 753 + 16 * opposite) == b
        assert value(u, BASE + 929 + 16 * opposite) == dust


def sweep(v, image):
    # Live-only cross-check spanning fractional notional, variable equity and
    # capped fees. Do not count these cases in either frozen transcript.
    rng = Random(455)
    partial = 0
    for i in range(48):
        if i % 2:
            size = rng.randrange(750_000_000, 810_000_000)
            mm, im, move = 5000, 6000, 4000
            mark = rng.randrange(605_000, 860_000)
        else:
            size = -rng.randrange(400_000_000, 490_000_000)
            mm, im, move = 9500, 10000, 9000
            mark = rng.randrange(1_050_000, 1_870_000)
        spec = (size, [mark], mm, im, move, rng.choice([0, 10, 25, 90]),
                rng.choice([0, 101, 10000, 10**9]), 10**16, 10**6)
        state = generate(v, spec)
        got, reference = (v.execute(program, state, [crank(v)], [v.signer], 1)
                          for program in (image, v.original))
        assert got[:-1] == reference[:-1] and got[1] is None, spec
        left = value(got[0][v.portfolio].data, 442)
        assert 0 < left <= abs(size)
        partial += left < abs(size)
    assert partial == 36
    print("48 extra live comparisons, 36 partial and 12 healthy")


def main(combined=None):
    v, reference_only = environment()
    marks.v = v
    suite = Transcript(v, combined or recipe, reference_only)
    expiry = Transcript(v, combined or recipe, reference_only)
    rows = json.loads(STATES.read_text())
    assert set(rows) == set(CASES)
    for name, spec in CASES.items():
        state = marks.deserialize(rows[name])
        if v.original:
            assert state == generate(v, spec), name
        ix = crank(v)
        slot = len(spec[1])
        if not reference_only:
            # These are local admissibility checks on changed account images.
            # They contribute no Rust cases or digest entries.
            for offset, code in ((196, 14), (8948, 19)):
                p = state[v.portfolio]
                changed = v.patch(p, offset, v.number(value(p.data, offset) + 1))
                bad_input = {**state, v.portfolio: changed}
                _, err, _, _, inner, _ = v.execute(suite.image, bad_input, [ix], [v.signer], slot)
                assert err == f"TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom({code}))))"
                assert not inner
        ok = name != "capacity"
        after = suite.run((name, "keeper"), state, [ix], [v.signer], slot, success=ok)
        if ok:
            verify(v, name, state, after)
            other = suite.run((name, "peer"), state, [crank(v, 99999, v.other)], [v.peer], slot)
            assert other == after
            bad = v.instruction(b"\xff", [v.market, v.portfolio])
            suite.run((name, "atomic"), state, [ix, bad], [v.signer], slot, success=False)
        else:
            assert state[v.market] == after[v.market] and after[v.market].data[1058] == 0
            err = v.execute(suite.image, state, [ix], [v.signer], slot)[1]
            assert err == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(23))))"
        readonly = v.Instruction(v.program, ix.data, [ix.accounts[0], ix.accounts[1],
                                                     v.Meta(v.portfolio, False, False)])
        suite.run((name, "readonly"), state, [readonly], [v.signer], slot, success=False)
        if name.startswith("booked"):
            pending = ledger(v, state)
            if not reference_only:
                p = pending[v.portfolio]
                wrong = v.patch(p, 9080, bytes([1 - p.data[9080]]))
                bad_input = {**pending, v.portfolio: wrong}
                _, err, _, _, inner, _ = v.execute(expiry.image, bad_input, [ix], [v.signer], slot + 2)
                assert err == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(21))))"
                assert not inner
            for delta in (0, 1, 2, 7):
                now = slot + delta
                out = expiry.run((name, delta), pending, [crank(v, 99999 if delta <= 1 else 0)],
                                 [v.signer], now, success=delta > 1)
                expected = pending[v.market]
                if delta > 1:
                    expected = v.patch(expected, 1045, v.number(now, 8))
                    expected = v.patch(expected, 1056, bytes([1, 4, 2]))
                assert out[v.market] == expected and out[v.portfolio] == pending[v.portfolio]
            expiry.run((name, "atomic"), pending, [ix, bad], [v.signer], slot + 2, success=False)
    suite.finish(REFERENCE, reference_only)
    expiry.finish(EXPIRY, reference_only)
    if not reference_only:
        print("28 additional model guard rollbacks outside both transcripts")
        if v.original:
            sweep(v, suite.image)


if __name__ == "__main__":
    main()
