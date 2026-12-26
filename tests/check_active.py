"""Replay active V16 Crank accounting on full portfolio and market images."""

from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_accounting as accounting
import check_crank as crank
import check_liquidation as liquidation
from check_settlement import Transcript, environment, opening, source

RUST_TRANSCRIPT = "d6f2c4ac6d169e6f394018e17aaf953369c7608d2b5849ce257ff2ae9fc8916a"
IMAGE = "9366628a83afdb8c25abe942ff657d10f6ff514126308101489aa101c97079e4"
BOUNDARIES = "451427e1c5968b56d495f11a41fb01d7f08c5c134d0701af9d93cbc6b44a5d3b"
SEEDS = HERE / "active_seeds.json"
SCALE = 10**12


def recipe():
    routes, options = crank.recipe()
    assert routes[0][0] == 5
    routes[0] = (5, source(HERE.parent / "src" / "active_crank_v16.root"))
    options["errors"]["custom.51"] = "InvalidInstructionData"
    return routes, options


def project(v, state, key, asset):
    if asset == 0:
        return accounting.projection(state, key)
    p, m = state[key].data, state[v.market].data
    shift = asset * crank.STRIDE
    assert opening.value(p, 357, 4) == asset
    assert opening.value(p, 361, 8) == opening.value(m, 1702+shift, 8)
    read = accounting.read
    side = p[369]
    args = [abs(read(p, 370, signed=True)), read(p, 386),
            read(m, 1783+shift+16*side, signed=True), read(m, 1815+shift+16*side, signed=True)]
    values = [read(p, 148), read(p, 164, signed=True), read(p, 196), read(p, 244+32*side),
              read(p, 260+32*side), read(p, 402, signed=True), read(p, 418, signed=True),
              read(m, 781), read(m, 797)]
    return args, values


def check_state(v, before, after, key, asset=0):
    """Independent signed division and domain arithmetic in unbounded integers."""
    accounting.v = v
    value = opening.value
    args, old = project(v, before, key, asset)
    new_args, result = project(v, after, key, asset)
    assert args[:2] == new_args[:2]
    assert accounting.expected(new_args, old) == result
    assert result[5:7] == new_args[2:]
    keys = (v.portfolio, v.peer_portfolio)
    m, p = after[v.market].data, after[key].data
    prior = before[v.market].data
    for address in before:
        if address not in (key, v.market, v.PAYER):
            assert before[address] == after[address]
    shift = asset * crank.STRIDE
    assert prior[1190:1190+shift] == m[1190:1190+shift]
    assert prior[2987+shift:] == m[2987+shift:]
    assert prior[1975+shift:2201+shift] == m[1975+shift:2201+shift]
    budgets = sum(value(m, 2201+i*crank.STRIDE) + value(m, 2217+i*crank.STRIDE)
                  for i in range(value(m, 498, 4)))
    assert budgets == value(m, 925) == value(m, 765)
    total = sum(value(after[k].data, 148) for k in keys)
    face = sum(value(after[k].data, 164) for k in keys)
    backing = sum(value(after[k].data, 196) for k in keys)
    assert value(m, 781) == total
    assert value(m, 749) == value(after[v.vault].data, 64, 8) == total + value(m, 765) + backing
    assert value(m, 797) == value(m, 829) == face
    assert value(m, 813) == value(m, 877) == face * SCALE
    assert value(m, 893) == backing * SCALE
    assert value(m, 981, 8) == value(prior, 981, 8) + int(old[:2] != result[:2])
    for side in (0, 1):
        credit, bucket = 2281 + shift + side*184, 2649 + shift + side*97
        loss_key = next(k for k in keys if after[k].data[369] == side)
        gain_key = next(k for k in keys if k != loss_key)
        gain = value(after[gain_key].data, 164)
        loss = value(after[loss_key].data, 196)
        assert value(m, credit) == value(m, credit+16) == gain * SCALE
        assert value(m, credit+32) == value(m, bucket+8) == loss * SCALE
        rate = min(SCALE, loss * SCALE // gain) if gain else SCALE
        assert value(m, credit+160) == rate
        if gain_key == key:
            assert value(p, 8932) == result[0] + gain * rate // SCALE
            if gain:
                assert value(p, 2660, 4) == asset*2 + side and value(p, 2664, 8) == asset+1
                assert value(p, 2672) == gain * SCALE
    quantity = new_args[0]
    effective, raw = value(m, 1727+shift, 8), value(m, 1719+shift, 8)
    lag = max(0, raw-effective if p[369] else effective-raw)
    penalty = (quantity * lag + 999_999) // 1_000_000
    notional = (quantity * effective + 999_999) // 1_000_000
    for offset, rate, floor in ((8948, 558, 518), (8964, 550, 502)):
        expected = max(value(m, floor), notional * value(m, rate, 8) // 10_000) + penalty
        assert value(p, offset) == expected
    assert value(p, 8996) == notional + penalty
    assert value(p, 8980) == max(0, value(p, 8964)-value(p, 8932))
    assert p[9012:9028] == m[1021:1037] and p[9028:9044] == m[981:997]
    assert p[9044:9052] == p[348:356] and p[9052] == 1
    return result[3] > old[3], result[4] > old[4]


def pre_loss(v, side, fee, cap):
    """Start from an actual fill and a new authenticated mark, before any Crank."""
    crank.v = opening.v = v
    ops = opening.setup(1)
    msg = v.init_message(1, 30, floor=375_000_000, move=6000, fee=fee, cap=cap)
    ops[0] = v.instruction(msg, [v.market], [v.mint])
    state = v.address_data(1)
    for instructions, signers, slot in (
            (ops, [v.signer, v.peer], 0),
            ([crank.mark(62, 1_000_000, hint=0)], [v.signer], 0),
            ([opening.trade(0, side * 250_000_000)], [v.signer, v.peer], 0),
            ([crank.mark(63, 1_000_000-side*500_000, hint=1)], [v.signer], 1)):
        state, error, *_ = v.execute(v.original, state, instructions, signers, slot)
        assert error is None, (side, fee, cap, error)
    return state


def distressed(v, suite, *, liquidate=False):
    """Bridge the existing six liquidation histories without replacing account bytes."""
    seeds = json.loads(SEEDS.read_text())
    targets = json.loads(liquidation.STATES.read_text())
    for key, seed, target in zip(liquidation.cases(), seeds, targets, strict=True):
        start = liquidation.restore(v, seed)
        if v.original:
            assert start == pre_loss(v, *key)
        observed = liquidation.crank(v, observed=True)
        fresh = suite.run(("loss", key), start, [observed], [v.signer], slot=1)
        assert fresh == liquidation.restore(v, target)
        check_state(v, start, fresh, v.portfolio)
        if liquidate:
            close = liquidation.crank(v)
            after = suite.run(("auto", key), fresh, [close], [v.signer], slot=1)
            liquidation.verify(v, fresh, after, *key)
            atomic = suite.run(("both", key), start, [observed, close], [v.signer], slot=1)
            liquidation.verify(v, fresh, atomic, *key)
            assert atomic == {**after, v.PAYER: atomic[v.PAYER]}


def before_mark(v, spec):
    size, _, mm, im, move, fee, cap, chunk, floor = spec
    state = v.address_data(1)
    state[crank.THIRD] = state[v.portfolio]
    ops = opening.setup(1)
    msg = bytearray(v.init_message(1, 30, floor=floor, margin=mm, move=move, fee=fee, cap=cap))
    opening.put(msg, 67, im, 8)
    opening.put(msg, len(msg)-32, chunk)
    ops[0] = v.instruction(bytes(msg), [v.market], [v.mint])
    ops.append(v.instruction(b"\x01", [v.market, crank.THIRD]))
    for instructions, signers in ((ops, [v.signer, v.peer]),
                                  ([crank.mark(62, 1_000_000, hint=0)], [v.signer]),
                                  ([opening.trade(0, size)], [v.signer, v.peer])):
        state, error, *_ = v.execute(v.original, state, instructions, signers, 0)
        assert error is None, (spec, error)
    return state


def partial(v, suite):
    """One atomic transaction versus successive instructions on the linked image."""
    import check_distress as distress
    crank.v = opening.v = v
    rows = json.loads((HERE / "active_partial.json").read_text())
    expected = json.loads(distress.STATES.read_text())
    assert set(rows) == {name for name, spec in distress.CASES.items() if len(spec[1]) == 1}
    for name, row in rows.items():
        spec = distress.CASES[name]
        start = crank.deserialize(row)
        if v.original:
            assert start == before_mark(v, spec)
        push = crank.mark(63, spec[1][0], hint=1)
        observe = crank.crank(target=v.portfolio, hint=1)
        close = distress.crank(v)
        after = suite.run(("all", name), start, [push, observe, close], [v.signer], slot=1)
        marked = suite.run(("mark", name), start, [push], [v.signer], slot=1)
        fresh = suite.run(("observe", name), marked, [observe], [], slot=1)
        check_state(v, marked, fresh, v.portfolio)
        assert fresh == crank.deserialize(expected[name])
        distress.verify(v, name, fresh, after)


def histories(v, suite):
    crank.v = opening.v = v
    seeds = json.loads(crank.SEEDS.read_text())
    funding = set()
    for name in ("balanced", "multi", "zero-rate"):
        start = crank.deserialize(seeds[name])
        if v.original:
            assert start == crank.generate(name)
        for price in (2_000_000, 500_000, 1_000_000):
            label = (name, price)
            mark = crank.mark(63, price)
            marked = suite.run(("push", label), start, [mark], [v.signer], slot=1)
            valid = crank.crank(target=v.portfolio)
            bad = crank.crank(asset=65535, target=v.peer_portfolio)
            suite.run(("atomic", label), start, [mark, valid, bad], [v.signer],
                      slot=1, success=False)
            suite.run(("feed", label), marked, [crank.crank(target=v.portfolio, feeds=1)],
                      slot=1, success=False)
            for reverse in (False, True):
                keys = [v.portfolio, v.peer_portfolio]
                if reverse:
                    keys.reverse()
                state = marked
                for step, t in enumerate((1, 2, 3, 3)):
                    for i, key in enumerate(keys):
                        before = state
                        op = crank.crank(target=key, hint=0 if step == 3 else 99_999)
                        state = suite.run(("active", label, reverse, step, i), before, [op], slot=t)
                        funding.add(check_state(v, before, state, key))
                        if step == 3:
                            # A later counterparty deposit can increase certified
                            # equity, but it cannot charge either flow a second time.
                            assert before[key].data[:8932] == state[key].data[:8932]
                            assert before[v.market] == state[v.market]
    assert funding == {(False, True), (True, False), (False, False)}


SLOTS = ((1, 3, 3, 456_789), (2, 3, 6, -1_234_567), (13, 14, 32, 1_000_001))


def selected_pair(v, asset, slots, capacity, size):
    ops = opening.setup(slots)
    msg = bytearray(ops[0].data)
    for at, x in ((131, 100), (139, 1), (147, 1000), (155, 10)):
        opening.put(msg, at, x, 8)
    ops[0] = v.instruction(bytes(msg), [v.market], [v.mint])
    state = v.address_data(capacity)
    for instructions, signers in ((ops, [v.signer, v.peer]),
                                  ([crank.mark(62, 1_000_000, asset)], [v.signer]),
                                  ([opening.trade(asset, size)], [v.signer, v.peer])):
        state, err, *_ = v.execute(v.original, state, instructions, signers)
        assert err is None, err
    return state


def boundaries(v, suite):
    crank.v = opening.v = v
    multi = json.loads((HERE / "active_slots.json").read_text())
    starts = {0: crank.deserialize(json.loads(crank.SEEDS.read_text())["zero-rate"])}
    for spec in SLOTS:
        asset = spec[0]
        starts[asset] = crank.deserialize(multi[str(asset)])
        if v.original:
            assert starts[asset] == selected_pair(v, *spec)
    for asset, start in starts.items():
        for price in ((999_999, 1_000_001) if not asset else (500_000, 2_000_000)):
            label = (asset, price)
            op = crank.mark(63, price, asset)
            marked = suite.run(("boundary", label), start, [op], [v.signer], slot=1)
            for reverse in (False, True):
                keys = [v.portfolio, v.peer_portfolio]
                if reverse:
                    keys.reverse()
                state = marked
                for step, slot in enumerate((1, 1, 2)):
                    for i, key in enumerate(keys):
                        old = state
                        ix = crank.crank(asset, key)
                        state = suite.run(("selected", label, reverse, step, i), old, [ix], slot=slot)
                        check_state(v, old, state, key, asset)
                    if asset == 0:
                        assert opening.value(state[v.market].data, 797) == 0
                        assert opening.value(state[v.market].data, 893) == SCALE


def controls(v, image, *, checks_backing_on_push=False):
    """Outside the transcript, unsupported state must not commit any writes."""
    start = crank.deserialize(json.loads(crank.SEEDS.read_text())["balanced"])
    valid = crank.crank(target=v.portfolio)
    push = crank.mark(63, 2_000_000)
    for count in (0, 2, 255):
        wire = bytearray(valid.data)
        wire[9] = count
        malformed = v.Instruction(v.program, bytes(wire), valid.accounts)
        got = v.execute(image, start, [malformed], [], 1)
        if v.original:
            assert got[:-1] == v.execute(v.original, start, [malformed], [], 1)[:-1]
        assert got[1] == "TransactionErrorInstructionError((1, Fieldless(InvalidInstructionData)))"
        assert not got[4]
    print("3 malformed observation counts rejected")
    for key, offset, data in [
            (v.market, 893, v.number(1)),             # unaligned backing
            (v.market, 2625, v.number(SCALE-1)),      # wrong source rate
            (v.market, 2746, v.number(2, 8)),         # wrong backing market
            (v.portfolio, 500, b"\x01"),             # hidden leg
            (v.portfolio, 2672, v.number(1)),         # claim with no PnL
            (v.portfolio, 434, v.number(1, 8)),       # unsupported epoch
            (v.portfolio, 8980, v.number(1)),         # already distressed
    ]:
        bad = {**start, key: v.patch(start[key], offset, data)}
        _, err, _, _, inner, _ = v.execute(image, bad, [push, valid], [v.signer], 1)
        code = 21 if key == v.portfolio and offset == 8980 else 14
        index = 1 if checks_backing_on_push and key == v.market and offset == 893 else 2
        assert err == f"TransactionErrorInstructionError(({index}, Tagged(InstructionErrorCustom({code}))))", (
            key, offset, err)
        assert not inner
    # Preserve the total backing but attribute it to the wrong domain.
    tiny = crank.deserialize(json.loads(crank.SEEDS.read_text())["zero-rate"])
    pair = [crank.mark(63, 1_000_001), crank.crank(target=v.peer_portfolio)]
    state, err, *_ = v.execute(image, tiny, pair, [v.signer], 1)
    assert err is None
    old = state[v.market].data
    for at, size in ((2281, 184), (2649, 97)):
        swapped = old[at+size:at+2*size] + old[at:at+size]
        state[v.market] = v.patch(state[v.market], at, swapped)
    _, err, *_ = v.execute(image, state, [valid], [], 1)
    assert err == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(21))))"

    # Alter a budget on another instrument. The selected slot alone still balances.
    slots = json.loads((HERE / "active_slots.json").read_text())
    start = crank.deserialize(slots["1"])
    existing = opening.value(start[v.market].data, 2201)
    start[v.market] = v.patch(start[v.market], 2201, v.number(existing+1))
    instructions = [crank.mark(63, 2_000_000, 1), crank.crank(1, v.portfolio)]
    _, err, *_ = v.execute(image, start, instructions, [v.signer], 1)
    assert err == "TransactionErrorInstructionError((2, Tagged(InstructionErrorCustom(14))))"
    print("9 additional state guard rollbacks")


def main(combined=None):
    v, reference_only = environment()
    suite = Transcript(v, combined or recipe, reference_only)
    histories(v, suite)
    distressed(v, suite)
    suite.finish(RUST_TRANSCRIPT, reference_only)
    suite.digest = sha256()
    suite.counts.clear()
    boundaries(v, suite)
    suite.finish(BOUNDARIES, reference_only)
    if not reference_only:
        if not combined:
            assert sha256(suite.image).hexdigest() == IMAGE
            previous = crank.Replay(suite.image, v.original)
            previous.run()
            assert previous.digest.hexdigest() == crank.TRANSCRIPT
            print("278 previous mark and empty-target observations preserved")
        controls(v, suite.image)


if __name__ == "__main__":
    main()
