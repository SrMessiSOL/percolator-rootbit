"""Check matched V16 position changes against Rust and a separate packed-state model."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_multislot as opening
from accounting import trade_balance
from check_multislot import HEADER, STRIDE, trade, value, put

IMAGE = "86e825c827376dfd689518dc1a208bcb1401b69bc9e1d0804e906e9deee72fd0"
EXTENDED_TRANSCRIPT = "1d5e303a2bd8aa69b4da814f6096e5c1e51e89036c70c279227e2441d6e2ec71"
RUST_TRANSCRIPT = "a0353d3707d3504aa6a96d31db830cb46edb6d711eda46eb0a69ac0c28cb7baa"
MAX = 10**14
LEG = 144


def book(asset):
    return HEADER + STRIDE * asset


def positions(account):
    slots = []
    for at in range(356, 2660, LEG):
        if account[at]:
            slots.append((value(account, at + 1, 4), int.from_bytes(account[at + 14:at + 30], "little", signed=True)))
        else:
            slots.append(None)
    return slots


def notional(m, asset, quantity):
    return (abs(quantity) * value(m, book(asset) + 537, 8) + 999_999) // 1_000_000


def model(before, ix):
    """Rebuild every leg and risk total from the remaining positions, without incremental risk math."""
    m = bytearray(before[v.market].data)
    asset = value(ix.data, 1, 2)
    delta = int.from_bytes(ix.data[3:19], "little", signed=True)
    rate = max(value(m, 144, 8), value(ix.data, 27, 8))
    quoted = (notional(m, asset, delta) * rate + 9_999) // 10_000
    slots = positions(before[v.portfolio].data)
    existing = {row[0]: i for i, row in enumerate(slots) if row is not None}
    index = existing.get(asset)
    previous = slots[index][1] if index is not None else 0
    updated = previous + delta
    assert 0 < abs(delta) <= MAX and abs(updated) <= MAX
    if previous * updated <= 0:
        if index is not None:
            slots[index] = None
        if updated:
            index = slots.index(None)
    if updated:
        slots[index] = asset, updated

    live = [row for row in slots if row]
    mask = sum(1 << i for i, row in enumerate(slots) if row)
    values = [notional(m, *row) for row in live]
    im = sum(max(value(m, 518), n * value(m, 558, 8) // 10_000) for n in values)
    mm = sum(max(value(m, 502), n * value(m, 550, 8) // 10_000) for n in values)
    after = before.copy()
    long_fee = short_fee = 0
    for sign, key in ((1, v.portfolio), (-1, v.peer_portfolio)):
        p = bytearray(before[key].data)
        paid = min(quoted, value(p, 148))
        if sign * delta > 0:
            long_fee = paid
        else:
            short_fee = paid
        capital = value(p, 148) - paid
        assert capital >= im
        put(p, 148, capital)
        for i, row in enumerate(slots):
            image = bytearray(LEG)
            put(image, 30, 10**15)
            if row:
                symbol, quantity = row
                put(image, 0, 1, 1)
                put(image, 1, symbol, 4)
                put(image, 5, value(m, book(symbol) + 512, 8), 8)
                put(image, 13, int(quantity * sign < 0), 1)
                put(image, 14, quantity * sign)
                put(image, 86, abs(quantity))
            start = 356 + LEG * i
            p[start:start + LEG] = image
        put(p, 348, mask, 8)
        for offset, amount in ((8932, capital), (8948, im), (8964, mm), (8980, 0), (8996, sum(values))):
            put(p, offset, amount)
        put(p, 9044, mask, 8)
        put(p, 9052, 1, 1)
        after[key] = v.patch(before[key], 0, p)
    fees = long_fee + short_fee
    for offset, change in ((765, fees), (781, -fees), (925, fees)):
        put(m, offset, value(m, offset) + change)
    put(m, 941, 2 * len(live), 8)
    at = book(asset)
    for offset in (785, 801, 865, 881):
        put(m, at + offset, abs(updated))
    for offset in (817, 825):
        put(m, at + offset, int(bool(updated)), 8)
    for offset, paid in ((1011, long_fee), (1027, short_fee)):
        put(m, at + offset, value(m, at + offset) + paid)
    assert value(m, 749) == value(m, 765) + value(m, 781)
    assert value(m, 781) == sum(value(after[k].data, 148) for k in (v.portfolio, v.peer_portfolio))
    assert value(m, 765) == value(m, 925) == sum(
        value(m, i + off) for i in range(HEADER, len(m), STRIDE) for off in (1011, 1027))
    after[v.market] = v.patch(before[v.market], 0, m)
    return after


class Changes(opening.Replay):
    def seed(self, label, capacity, ops):
        after = self.test(("setup", label), v.address_data(capacity), ops,
                          cpi=sum(op.data[0] in (3, 9) for op in ops))
        self.validate(after, 1)
        return after

    def step(self, label, state, asset, size, fee=15, reported=900_000):
        ix = trade(asset, size, fee, reported)
        prior = dict(row for row in positions(state[v.portfolio].data) if row).get(asset, 0)
        now = prior + size
        action = ("open" if not prior else "close" if not now else "reverse" if prior * now < 0
                  else "increase" if abs(now) > abs(prior) else "reduce")
        after = self.test((action, label, asset, size), state, [ix])
        trade_balance(v, state, after, ix)
        expected = model(state, ix)
        expected[v.PAYER] = after[v.PAYER]
        assert expected == after, (label, action, asset, size)
        self.validate(after, 6)
        return after

    def sequences(self):
        # Distinct effective marks, position floors and directions, at every allocation size.
        for capacity in range(1, 33):
            count = min(capacity, 14)
            start = self.seed(capacity, capacity, opening.setup(
                count, base=31, price=(917, 1_234_567, 1_000_000)[capacity % 3], floor=10,
                insurance=100_001 if capacity % 2 else 0))
            asset = count - 1
            sign = 1 if capacity % 2 else -1
            state = start
            for n, delta in enumerate((1_000_001, 231, -1_000_231, -1, -1, 2, -1)):
                state = self.step((capacity, n), state, asset, delta * sign, 37 + n, 1 if n % 2 else 10**12)
            assert value(state[v.portfolio].data, 348, 8) == 0
            assert state[v.portfolio].data[9052] == 1

        # Close a low leg, resize a later leg in place, then reverse it into the hole.
        start = self.seed("holes", 5, opening.setup(4))
        state = start
        operations = [(2, -1234), (0, 123), (1, -991), (2, 1234), (1, 100), (1, -100),
                      (1, 1500), (3, 10), (0, -123), (1, -509), (3, -10), (2, 400)]
        for n, ((asset, delta), mask) in enumerate(zip(operations, (1, 3, 7, 6, 6, 6, 3, 7, 5, 4, 0, 1), strict=True)):
            state = self.step(("holes", n), state, asset, delta)
            assert value(state[v.portfolio].data, 348, 8) == mask
            if n == 3:
                self.denials(state, 1, 5)
        # Fill every asset, then change and close nonconsecutive positions in both directions.
        state = self.seed("full", 32, opening.setup(14))
        for n in range(14):
            state = self.step("full", state, n, (-1)**n * (100 + n))
        for n in (13, 0, 7, 3, 11, 5, 2, 12, 6, 10, 9, 4, 1, 8):
            for delta in (20, -40, -(80 + n)):
                state = self.step("drain", state, n, delta * (-1)**n)
        assert not any(positions(state[v.portfolio].data))
        self.step("restart", state, 13, 11)

    def limits(self):
        # Saturating payment on the last close. A partial reduction still needs margin.
        for sign in (-1, 1):
            ops = opening.setup(3, base=0)
            msg = bytearray(v.init_message(3, 0, floor=100, margin=4000, move=100))
            put(msg, 67, 5000, 8)
            ops[0] = v.instruction(bytes(msg), [v.market], [v.mint])
            for i, funds in ((2, 60_000), (4, 200_000)):
                ops[i] = v.Instruction(v.program, b"\x03" + v.number(funds), ops[i].accounts)
            state = self.seed(("asymmetric", sign), 5, ops)
            state = self.step("funded", state, 2, sign * 100_000, 0)
            boundary = self.step("margin", state, 2, -sign * 20_001, 10_000)
            assert value(boundary[v.portfolio].data, 148) == value(boundary[v.portfolio].data, 8948) == 39_999
            for q in (20_002, 99_999, 100_001):
                self.test(("underfunded", sign, q), state, [trade(2, -sign * q, 10_000)], success=False)
            flat = self.step("capped", state, 2, -sign * 100_000, 10_000, 11111)
            assert [value(flat[k].data, 148) for k in (v.portfolio, v.peer_portfolio)] == [0, 100_000]
            fees = [value(flat[v.market].data, book(2) + i) for i in (1011, 1027)]
            assert fees == ([100_000, 60_000] if sign > 0 else [60_000, 100_000])

        state = self.seed("limit", 1, opening.setup(1, base=0, price=1, insurance=0))
        for sign in (-1, 1):
            near = self.step("near", state, 0, sign * (MAX - 1), 0)
            cap = self.step("cap", near, 0, sign, 0)
            self.step("cross", near, 0, -sign * MAX, 0)
            self.step("exact", cap, 0, -sign * MAX, 0)
            for delta in (sign, -sign * (MAX + 1), -(1 << 127), (1 << 127) - 1):
                self.test(("size", sign, delta), cap, [trade(0, delta, 0)], success=False)

    def atomic(self):
        # Changes are in one transaction with the actual initialization and token calls.
        start = v.address_data(5)
        ops = opening.setup(3)
        for delta in (1_000_001, 300_001, -10_002, -1_290_000):
            ops.append(trade(2, delta))
        for label, extra in (("flat", []), ("reuse", [trade(1, -400)]),
                             ("bad-index", [trade(3, 2)]), ("margin", [trade(0, 500_000_000)])):
            ok = label in ("flat", "reuse")
            result = self.test(("atomic", label), start, ops + extra, success=ok, cpi=3)
            if ok:
                self.validate(result, 6)
                assert value(result[v.portfolio].data, 348, 8) == int(bool(extra))

    def extended(self):
        """The fixed prefix is required. Extra bytes remain outside position state."""
        ops = opening.setup(3)
        for left, right in ((1, 0), (0, 1), (7, 257)):
            key = (left, right)
            start = v.address_data(5)
            for account, extra in ((v.portfolio, left), (v.peer_portfolio, right)):
                start[account] = v.Account(10**9, b"\xa5" * (v.N + extra), v.program)
            state = self.test(("extended-setup", key), start, ops, cpi=3)
            self.validate(state, 1)
            # Initialization clears the entire account, including the extension.
            for dest, extra, marker in ((v.portfolio, left, 0x37), (v.peer_portfolio, right, 0x81)):
                assert state[dest].data[v.N:] == bytes(extra)
                state[dest] = v.patch(state[dest], v.N, bytes([marker]) * extra)
            # model() rebuilds the prefix and carries forward the original suffix verbatim.
            for delta in (1234, 500, -750, -984):
                state = self.step(("suffix", key), state, 2, delta)
            self.test(("extended-atomic", key), start, ops + [trade(2, 1234)], cpi=3)
            self.test(("extended-rollback", key), start, ops + [trade(2, 1234), trade(3, 1)],
                      success=False, cpi=3)

    def run(self):
        self.sequences()
        self.limits()
        self.atomic()


def main():
    if not __debug__:
        raise SystemExit("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path, nargs="?", help="directory containing the pinned Rust ELF")
    parser.add_argument("--validator", type=Path, help="Rust certificate validator")
    parser.add_argument("--reference-only", action="store_true", help="collect the transcript from Rust alone")
    args = parser.parse_args()
    opening.load_tests(args.artifacts)
    global v
    import initialization_vm as v
    opening.v = v
    from check_v16_policy import CONTROL
    if args.artifacts:
        assert sha256(v.original).hexdigest() == CONTROL
    if args.reference_only:
        if v.original is None:
            parser.error("the reference ELF is required")
        image = v.original
    else:
        image = opening.build(rust_transfers=True, joined=True, dynamic_market=True, multislot=True, positions=True)
        print("positions", len(image), sha256(image).hexdigest(), flush=True)
        assert sha256(image).hexdigest() == IMAGE

    reference = None if args.reference_only else v.original
    suite = Changes(image, reference)
    suite.run()
    digest = suite.digest.hexdigest()
    print(dict(suite.counts), "positions transcript", digest, flush=True)
    if not args.reference_only:
        assert digest == RUST_TRANSCRIPT
    extended = Changes(image, reference)
    extended.extended()
    ext_digest = extended.digest.hexdigest()
    print(dict(extended.counts), "extended transcript", ext_digest, flush=True)
    if not args.reference_only:
        assert ext_digest == EXTENDED_TRANSCRIPT
    if args.validator:
        for group in (suite, extended):
            checked = subprocess.run([str(args.validator.resolve())], input=group.post, stdout=subprocess.PIPE, check=True)
            summary = checked.stdout.decode().strip()
            counts = group.counts
            assert summary == "validated open={} trade={}".format(counts["validated", 1], counts["validated", 6])
            print(summary)
    if not args.reference_only:
        previous = opening.Replay(image, reference, resize=True)
        previous.run()
        assert previous.digest.hexdigest() == opening.RUST_TRANSCRIPT
        print("Opening transcript preserved", previous.digest.hexdigest())
        from check_frozen import check_observations
        check_observations(image, True, "positions")


if __name__ == "__main__":
    main()
