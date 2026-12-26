"""Replay distinct-asset V16 trades on one ELF. Default to the pinned Rust transcript."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_v16_integrated import build, load_tests

IMAGE = "8d5aa3b7ed1b093c3004b246d158b3835eac8106f24a8e0b90727488673f93a1"
# Produced by --reference-only. All tracked account bytes and signed inputs are included.
RUST_TRANSCRIPT = "1d30bcf6ddac096db11ae2c9242d9b8f8fa066112564be204c353618bb5d0dbe"
HEADER, STRIDE = 1190, 1797


def value(buf, offset, width=16):
    return int.from_bytes(buf[offset:offset + width], "little")


def put(buf, offset, val, width=16):
    assert 0 <= offset <= len(buf) - width
    buf[offset:offset + width] = v.number(val, width)


def setup(active, base=30, price=1_000_000, insurance=100_001, floor=1):
    msg = bytearray(v.init_message(active, base, floor=floor))
    put(msg, 19, price, 8)
    ops = [v.instruction(bytes(msg), [v.market], [v.mint])]
    for who, dest, funds in ((v.owner, v.portfolio, v.user), (v.other, v.peer_portfolio, v.peer_user)):
        ops.append(v.instruction(b"\x01", [v.market, dest], signed=[who]))
        ops.append(v.instruction(b"\x03" + v.number(500_000_000),
                                 [v.market, dest, funds, v.vault], [v.spl], [who]))
    if insurance:
        ops.append(v.instruction(b"\x09" + v.number(insurance), [v.market, v.user, v.vault], [v.spl]))
    return ops


def trade(asset, size, fee=15, reported=900_000):
    data = b"\x06" + v.number(asset, 2) + v.number(size) + v.number(reported, 8) + v.number(fee, 8)
    return v.instruction(data, [v.market, v.portfolio, v.peer_portfolio], signed=[v.owner, v.other])


def expected(before, ix):
    """Patch a copy of every affected account using the wire ABI, never candidate bytes."""
    state = before.copy()
    m = bytearray(before[v.market].data)
    asset = value(ix.data, 1, 2)
    size = int.from_bytes(ix.data[3:19], "little", signed=True)
    selected = HEADER + asset * STRIDE
    assert asset < value(m, 498, 4) <= (len(m) - HEADER) // STRIDE
    assert value(m, selected + 785) == value(m, selected + 801) == 0
    price = value(m, selected + 537, 8)
    notional = (abs(size) * price + 999_999) // 1_000_000
    fee = (notional * max(value(m, 144, 8), value(ix.data, 27, 8)) + 9_999) // 10_000
    mm = max(value(m, 502), notional * value(m, 550, 8) // 10_000)
    im = max(value(m, 518), notional * value(m, 558, 8) // 10_000)
    for at, change in ((765, 2 * fee), (781, -2 * fee), (925, 2 * fee)):
        put(m, at, value(m, at) + change)
    put(m, 941, value(m, 941, 8) + 2, 8)
    for at in (785, 801, 865, 881):
        put(m, selected + at, abs(size))
    for at in (817, 825):
        put(m, selected + at, 1, 8)
    for at in (1011, 1027):
        put(m, selected + at, value(m, selected + at) + fee)
    assert sum(value(m, start + off) for start in range(HEADER, len(m), STRIDE)
               for off in (1011, 1027)) == value(m, 925) == value(m, 765)
    assert value(m, 749) == value(m, 765) + value(m, 781)
    state[v.market] = v.patch(before[v.market], 0, m)
    for dest, quantity in ((v.portfolio, size), (v.peer_portfolio, -size)):
        p = bytearray(before[dest].data)
        capital = value(p, 148) - fee
        put(p, 148, capital)
        bitmap = value(p, 348, 8)
        count = bitmap.bit_count()
        assert count < 16 and bitmap == (1 << count) - 1
        assert value(m, 941, 8) == 2 * (count + 1)
        leg = 356 + count * 144
        for at in (348, 9044):
            put(p, at, bitmap | (1 << count), 8)
        put(p, leg, 1, 1)
        put(p, leg + 1, asset, 4)
        put(p, leg + 5, value(m, selected + 512, 8), 8)
        put(p, leg + 13, int(quantity < 0), 1)
        put(p, leg + 14, quantity)
        put(p, leg + 86, abs(quantity))
        put(p, 8932, capital)
        for at, inc in ((8948, im), (8964, mm), (8996, notional)):
            put(p, at, value(p, at) + inc)
        put(p, 9052, 1, 1)
        assert capital >= value(p, 8948)
        state[dest] = v.patch(before[dest], 0, p)
    assert value(m, 781) == sum(value(state[k].data, 148) for k in (v.portfolio, v.peer_portfolio))
    return state


class Replay:
    def __init__(self, image, reference, *, resize=False):
        self.resize = resize
        self.image = image
        self.reference = reference
        self.digest = sha256()
        self.counts = Counter()
        self.post = bytearray()
        self.cu = []

    def test(self, label, state, ops, *, success=True, signers=None, cpi=0):
        signers = [v.signer, v.peer] if signers is None else signers
        got = v.execute(self.image, state, ops, signers)
        if self.reference is not None:
            ref = v.execute(self.reference, state, ops, signers)
            assert ref[:-1] == got[:-1], (label, ref[1], got[1])
        else:
            ref = got
        after, err, wire, fee, inner, used = got
        assert (err is None) == success and len(inner) == cpi and len(wire) <= 1232, (label, err)
        self.counts[label[0], success] += 1
        # Preserve transaction identity, program errors, fees, full tracked state and all CPIs.
        def image_hash(accounts):
            return [(str(k), sha256(bytes(a)).hexdigest()) for k, a in accounts.items()]
        record = [label, image_hash(state), wire.hex(), fee, err, image_hash(after),
                  [(x.program_id_index, bytes(x.accounts).hex(), bytes(x.data).hex()) for x in inner]]
        self.digest.update(json.dumps(record, separators=(",", ":")).encode() + b"\n")
        if label[0] == "chain" and label[1] == 32:
            self.cu.append((label[-1], ref[-1], used))
        if label[0] == "atomic":
            print(label, len(wire), "bytes", "reference CU", ref[-1] if v.original else "offline",
                  "tested CU", used, err)
        return after

    def validate(self, state, tag):
        m = bytes(state[v.market].data)
        for dest in (v.portfolio, v.peer_portfolio):
            p = bytes(state[dest].data)
            self.post.extend(struct.pack("<BII", tag, len(m), len(p)) + m + p)
            self.counts["validated", tag] += 1

    def fill(self, label, start, ix):
        after = self.test(label, start, [ix])
        model = expected(start, ix)
        model[v.PAYER] = after[v.PAYER]  # execute independently checks the exact payer debit.
        assert model == after, ("unexpected bytes", label)
        self.validate(after, 6)
        return after

    def run(self):
        # Each observation here starts from an empty pair. Physical storage can exceed the active set.
        for capacity in range(1, 33):
            active = min(capacity, 14)
            start = self.test(("setup", capacity), v.address_data(capacity), setup(active), cpi=3)
            self.validate(start, 1)
            for index in range(active):
                size = (-1 if (capacity + index) % 2 else 1) * (1_000_001 + index)
                self.fill(("opening", capacity, index), start, trade(index, size, 15 + 2 * index))
            for index in sorted({active, capacity, 65535}):
                self.test(("index", capacity, index), start, [trade(index, 7)], success=False)

        sequences = (
            (32, (13, 0, 2, 8, 4, 3, 11, 6, 5, 1, 7, 9, 12, 10), 30, 1_000_000, 100_001, 1),
            (5, (2, 0, 1), 0, 1_234_567, 0, 1),
            (18, (1, 3, 2, 0), 41, 917, 12_345, 10),
        )
        for capacity, order, base, price, insurance, floor in sequences:
            ops = setup(len(order), base, price, insurance, floor)
            state = self.test(("setup-chain", capacity), v.address_data(capacity), ops,
                              cpi=2 + int(bool(insurance)))
            self.validate(state, 1)
            if capacity == 5:
                self.distinct_price(state)
            for step, index in enumerate(order):
                size = (-1 if step % 2 else 1) * (step + 1 if capacity == 18 else 1_000_001 + step)
                ix = trade(index, size, 15 if capacity == 32 else 71, 9999)
                if step == 1:
                    self.denials(state, index, capacity)
                state = self.fill(("chain", capacity, step, index), state, ix)
                if step == 0 and capacity == 5:
                    self.boundaries(state, ix)
        # Combined seven-, eight- and nine-instruction histories with no preloaded Rust state.
        ops = setup(3)
        for i, asset in enumerate((2, 0, 1)):
            ops.append(trade(asset, (-1)**i * (1_000_001 + i)))
            after = self.test(("atomic", i + 1), v.address_data(5), ops, cpi=3)
            self.validate(after, 6)
        for name, last in (("index", trade(3, 1)), ("margin", trade(1, 499_999_999))):
            self.test(("atomic", name), v.address_data(5), ops[:-1] + [last], success=False, cpi=3)

    def distinct_price(self, state):
        # Initialization gives every asset the same price. A separate synthetic
        # control detects incorrectly pricing slot 2 from slot 0 or from the wire.
        selected = HEADER + 2 * STRIDE
        raw = bytearray(state[v.market].data)
        for offset in (168, 200, 529, 537, 545):
            put(raw, selected + offset, 2_200_001, 8)
        before = {**state, v.market: v.patch(state[v.market], 0, raw)}
        ix = trade(2, -1_000_001, 30, 9999)
        got = v.execute(self.image, before, [ix], [v.signer, v.peer])
        if self.reference:
            ref = v.execute(self.reference, before, [ix], [v.signer, v.peer])
            assert ref[:-1] == got[:-1]
        model = expected(before, ix)
        assert got[1] is None and {**model, v.PAYER: got[0][v.PAYER]} == got[0]
        assert value(got[0][v.portfolio].data, 8996) == 2_200_004
        assert value(got[0][v.portfolio].data, 148) == 500_000_000 - 6601
        print("separate price control passed for asset 2")

    def denials(self, state, index, capacity):
        for name, size, fee, reported in (
            ("zero", 0, 15, 1), ("min", -(2**127), 15, 1), ("fee", 7, 10001, 1),
            ("price", 7, 15, 0), ("max-price", 7, 15, 10**12 + 1),
            ("margin", 10**14, 15, 1),
        ):
            self.test(("invalid", capacity, name), state, [trade(index, size, fee, reported)], success=False)
        ix = trade(index, 2001)
        for pos in range(5):
            metas = [v.Meta(m.pubkey, m.is_signer and i != pos, m.is_writable and i != pos)
                     for i, m in enumerate(ix.accounts)]
            signers = [k for i, k in enumerate((v.signer, v.peer)) if i != pos]
            self.test(("permission", capacity, pos), state, [v.Instruction(v.program, ix.data, metas)],
                      success=False, signers=signers)

    def boundaries(self, state, ix):
        # A second fill on the same asset is valid upstream. Report this separately.
        if v.original is not None:
            assert v.execute(v.original, state, [ix], [v.signer, v.peer])[1] is None
        if self.image == v.original:
            return
        again = v.execute(self.image, state, [ix], [v.signer, v.peer])
        if self.resize:
            assert again[1] is None
            if self.reference is not None:
                assert again[:-1] == v.execute(self.reference, state, [ix], [v.signer, v.peer])[:-1]
        else:
            assert "InstructionErrorCustom(14)" in again[1]
            print("same-asset resize rejected by candidate, outside the distinct-asset contract")
        # Deliberately inconsistent histories. Candidate guards must reject and roll back.
        for key, offset in ((v.portfolio, 348), (v.portfolio, 357), (v.portfolio, 370),
                            (v.peer_portfolio, 9044), (v.peer_portfolio, 8948),
                            (v.market, 925), (v.market, 941), (v.market, 745),
                            (v.market, 1975 + 2 * STRIDE), (v.market, 2201 + 2 * STRIDE)):
            before = state[key]
            bad = v.patch(before, offset, bytes([before.data[offset] ^ 1]))
            denied = v.execute(self.image, {**state, key: bad}, [trade(0, 7)], [v.signer, v.peer])
            assert denied[1] is not None, offset
        print("10 inconsistent histories rejected")


def main():
    global v
    if not __debug__:
        raise SystemExit("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path, nargs="?", help="local directory containing the Rust ELF")
    parser.add_argument("--validator", type=Path, help="Rust post-state validator")
    parser.add_argument("--reference-only", action="store_true", help="print a digest from Rust alone")
    parser.add_argument("--strict", action="store_true", help="fail on the known same-asset resize gap")
    args = parser.parse_args()
    load_tests(args.artifacts)
    import initialization_vm as v
    from check_v16_policy import CONTROL
    if args.artifacts:
        assert sha256(v.original).hexdigest() == CONTROL
    if args.reference_only:
        if v.original is None:
            parser.error("the reference ELF is required")
        suite = Replay(v.original, None)
    else:
        image = build(rust_transfers=True, joined=True, dynamic_market=True, multislot=True)
        print("combined", len(image), sha256(image).hexdigest(), flush=True)
        assert sha256(image).hexdigest() == IMAGE
        suite = Replay(image, v.original)
    suite.run()
    digest = suite.digest.hexdigest()
    print(dict(suite.counts), "transcript", digest)
    if v.original is not None:
        print("14 openings (index, Rust CU, tested CU)", suite.cu)
    if args.validator:
        checked = subprocess.run([str(args.validator.resolve())], input=suite.post,
                                 stdout=subprocess.PIPE, check=True)
        summary = checked.stdout.decode().strip()
        assert summary == "validated open={} trade={}".format(suite.counts["validated", 1],
                                                              suite.counts["validated", 6])
        print(summary)
    if not args.reference_only:
        assert digest == RUST_TRANSCRIPT, "difference from the Rust-only observations"
        if args.strict:
            raise SystemExit("same-asset resize remains unsupported")


if __name__ == "__main__":
    main()
