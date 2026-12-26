"""Optional V16 Crank, ConfigureAuthMark and PushAuthMark, replayed in fresh banks."""

import argparse
import base64
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_multislot as opening
from check_v16_integrated import ERRORS, load_tests
from rb.dispatch import bundle
from rb.project import source
from solders.pubkey import Pubkey

SEEDS = HERE / "crank_seeds.json"
TRANSCRIPT = "23ced1bac4f4e42c5eed039acee734317ee1e573c2e4b4cb5a99cb8fa3b66d85"
THIRD = Pubkey.from_bytes(bytes([146]) * 32)
HEADER, STRIDE = 1190, 1797
ADL = 10**15


def recipe():
    entries = [(5, "crank"), (62, "configure_auth_mark"), (63, "push_auth_mark")]
    options = dict(outline=True, errors={**ERRORS, "custom.35": 19, "custom.43": 26},
                   decode_first=True)
    return [(tag, source(HERE.parent / "src" / (name + "_v16.root")))
            for tag, name in entries], options


def mark(tag, price, asset=0, signer=None, hint=99_999):
    data = struct.pack("<BHQQ", tag, asset, hint, price)
    return v.instruction(data, [v.market], signed=[signer or v.owner])


def crank(asset=0, target=None, feeds=0, hint=99_999):
    data = struct.pack("<BQBHB", 5, hint, 1, asset, feeds)
    # The keeper is neither the owner nor a required signer.
    return v.Instruction(v.program, data, [v.Meta(v.other, False, False),
                                           v.Meta(v.market, False, True),
                                           v.Meta(target or THIRD, False, True)])


# Build all starting snapshots with the pinned Rust image alone. Keep the
# mark, time, rate and funding position variable across histories.
SCENARIOS = {
    # active, capacity, move cap, dt cap, absolute rate cap, paired position
    "flat": (3, 5, 10_000, 1, 0, 0),
    "large": (14, 32, 10_000, 1, 0, 0),
    "balanced": (1, 1, 100, 1, 1000, 1_000_000),
    "multi": (3, 6, 125, 2, 10_000, -1_234_567),
    "zero-rate": (1, 1, 55, 1, 0, 456_789),
}


def generate(name, image=None):
    active, capacity, move, dt, rate, amount = SCENARIOS[name]
    ops = opening.setup(active)
    msg = bytearray(ops[0].data)
    for at, number in ((131, move), (139, dt), (147, rate), (155, 10)):
        opening.put(msg, at, number, 8)
    ops[0] = v.instruction(bytes(msg), [v.market], [v.mint])
    ops.append(v.instruction(b"\x01", [v.market, THIRD]))
    state = v.address_data(capacity)
    state[THIRD] = state[v.portfolio]
    if amount:
        ops = [ops, [mark(62, 1_000_000)], [opening.trade(0, amount)]]
    else:
        ops = [ops]
    for i, group in enumerate(ops):
        state, error, *_ = v.execute(v.original if image is None else image, state, group,
                                     [v.signer] if i == 1 else [v.signer, v.peer])
        assert error is None, (name, i, error)
    return state


def serialize(state):
    return [[str(key), base64.b64encode(zlib.compress(bytes(account), 9)).decode()]
            for key, account in state.items()]


def deserialize(rows):
    return {Pubkey.from_string(key): v.Account.from_bytes(
            zlib.decompress(base64.b64decode(data, validate=True))) for key, data in rows}


def read(raw, at, width=8, signed=False):
    return int.from_bytes(raw[at:at+width], "little", signed=signed)


def check_model(before, after, ix, now):
    """Independent mathematical control for the refreshed segment."""
    tag = ix.data[0]
    new = after[v.market].data
    old = before[v.market].data
    index = read(ix.data, 10 if tag == 5 else 1, 2)
    origin = HEADER + STRIDE * index
    for off in range(HEADER, len(new), STRIDE):
        if off != origin:
            assert old[off:off+STRIDE] == new[off:off+STRIDE]
    assert old[749:1021] == new[749:1021]  # no collateral or accounting movement
    if tag != 5:
        asked = read(ix.data, 11)
        assert read(new, origin+168) == read(new, origin+200) == asked
        assert read(new, origin+176) == read(new, origin+216) == now
        assert new[origin] == 3
        if tag == 63:
            assert old[origin+512:] == new[origin+512:]
        else:
            assert read(new, origin+537) == asked and read(new, origin+553) == now
        return
    target = read(old, origin+200)
    prior = read(old, origin+537)
    last = read(old, origin+553)
    dt = min(now-last, read(old, 614))
    exposed = read(old, origin+785, 16) > 0
    limit = prior * read(old, 638) * dt // 10_000
    price = min(prior+limit, max(prior-limit, target)) if exposed else target
    premium = abs(target-price) * 10**9 // price
    rate = min(premium, read(old, 622)) * (1 if target >= price else -1)
    if read(old, origin+176) > last or not exposed:
        rate = 0
    funded = rate * dt * price // 10**9
    assert read(new, origin+529) == target
    assert read(new, origin+537) == read(new, origin+545) == price
    account_before = before[ix.accounts[2].pubkey].data
    refresh = not account_before[9052] or account_before[9012:9028] != new[1021:1037]
    segments = 2 if refresh and not rate else 1
    through = min(now, last + segments * read(old, 614))
    assert read(new, origin+553) == read(new, 1037) == through
    assert read(new, 1045) == now and new[1055] == int(through < now)
    for offset, delta in ((593, price-prior), (609, prior-price), (625, -funded), (641, funded)):
        at = origin+offset
        assert read(new, at, 16, True) - read(old, at, 16, True) == delta * ADL
    assert read(new, 1021) == read(old, 1021) + (read(old, origin+529) != target) + (exposed and price != prior)
    assert read(new, 1029) == read(old, 1029) + int(bool(dt and rate))
    target_key = ix.accounts[2].pubkey
    account = after[target_key].data
    assert account[:8932] == before[target_key].data[:8932]
    assert account[9012:9028] == new[1021:1037] and account[9052] == 1
    assert account[8932:8948] == account[148:164]


class Replay:
    def __init__(self, code, reference):
        self.image, self.reference = code, reference
        self.digest = sha256()
        self.counts = Counter()

    def step(self, state, ix, now, *, error=None, signers=None):
        ops = ix if isinstance(ix, list) else [ix]
        if signers is None:
            signers = [] if ops[0].data[0] == 5 else [v.signer]
        got = v.execute(self.image, state, ops, signers, slot=now)
        after, err, wire, fee, inner, cu = got
        if self.reference:
            ref = v.execute(self.reference, state, ops, signers, slot=now)
            if ref[:-1] != got[:-1]:
                changes = [(str(k)[:4], i, x, y) for k in after
                           for i, (x, y) in enumerate(zip(after[k].data, ref[0][k].data)) if x != y]
                raise ValueError((self.name, now, [op.data.hex() for op in ops], err, ref[1], changes[:22]))
        assert not inner and len(wire) < 1233
        if error is None:
            assert err is None, (self.name, now, err, ix)
            if len(ops) == 1:
                check_model(state, after, ix, now)
        else:
            assert err == f"TransactionErrorInstructionError(({len(ops)}, Tagged(InstructionErrorCustom({error}))))", (error, err)
        self.counts[(ops[0].data[0], err is None)] += 1

        def images(rows):
            return [[str(key), sha256(bytes(a)).hexdigest()] for key, a in rows.items()]
        record = [self.name, now, images(state), wire.hex(), fee, err, images(after), inner]
        self.digest.update(json.dumps(record, separators=(",", ":")).encode() + b"\n")
        return after

    def maintenance_control(self, start):
        """A live flat refresh must leave the configured maintenance rate untouched."""
        assert read(start[v.market].data, 112, 16) == 0
        rate = v.number(123)
        alternate = {**start, v.market: v.patch(start[v.market], 112, rate)}
        for now in (1, 12):
            ops = [crank(target=v.portfolio)]
            baseline = v.execute(self.image, start, ops, [], slot=now)
            observed = v.execute(self.image, alternate, ops, [], slot=now)
            assert baseline[1] is None and baseline[1:-1] == observed[1:-1]
            assert observed[0] == {**baseline[0],
                                   v.market: v.patch(baseline[0][v.market], 112, rate)}
            if self.reference:
                for state, result in ((start, baseline), (alternate, observed)):
                    expected = v.execute(self.reference, state, ops, [], slot=now)
                    assert expected[:-1] == result[:-1], ("maintenance", now)

    def run(self):
        seeds = json.loads(SEEDS.read_text())
        assert set(seeds) == set(SCENARIOS)
        for self.name in SCENARIOS:
            start = deserialize(seeds[self.name])
            if v.original:
                assert generate(self.name) == start, self.name
            if self.name == "flat":
                self.maintenance_control(start)
            active, capacity, move, dt, rate, amount = SCENARIOS[self.name]
            if amount:
                self.exposed(start, dt)
            else:
                self.flat(start, active)
            # Repeat an unchanged authenticated clock until the selected
            # asset catches up. Distinguish initially stale and current certs.
            for pushed_at in ((None, 0, 5) if amount else (None,)):
                state = start
                if pushed_at is not None:
                    state = self.step(state, mark(63, 2_000_000), pushed_at)
                for _ in range(5):
                    state = self.step(state, crank(), 5)
                assert read(state[v.market].data, 1037) == 5
                assert state[v.market].data[1055] == 0

    def flat(self, start, active):
        step = self.step
        for asset in (0, active-1):
            step(start, crank(asset, v.portfolio), 1)
            step(start, mark(63, 1, asset), 0, error=8)
            for tag, error in ((62, 9), (63, 26)):
                step(start, mark(tag, 0, asset), 0, error=error)
                step(start, mark(tag, 10**12+1, asset), 0, error=error)
            step(start, mark(62, 41, asset, v.other), 0, error=8, signers=[v.peer])
            ready = step(start, mark(62, 123_456, asset, hint=0), 11)
            step(ready, mark(62, 41, asset), 10, error=19)
            step(ready, mark(63, 41, asset), 10, error=19)
            step(ready, crank(asset), 10, error=19)
            step(ready, mark(63, 41, asset, v.other), 11, error=8, signers=[v.peer])
            for price in (1, 1_000_000, 10**12):
                marked = step(ready, mark(63, price, asset), 12)
                state = step(marked, crank(asset), 12)
                step(state, crank(asset, hint=0), 12)
            step(ready, [mark(63, 456_789, asset), crank(asset)], 12)
            step(ready, [mark(63, 456_789, asset), crank(asset), crank(active)], 12, error=9)
        for asset in (active, 65535):
            step(start, crank(asset), 1, error=9)
            step(start, mark(62, 1, asset), 1, error=9)
            step(start, mark(63, 1, asset), 1, error=9)
        step(start, crank(feeds=1), 1, error=9)
        for key in (v.market, THIRD):
            original = crank()
            metas = [v.Meta(a.pubkey, a.is_signer, a.pubkey != key and a.is_writable) for a in original.accounts]
            step(start, v.Instruction(v.program, original.data, metas), 1, error=7)
        invalid = dict(start)
        invalid[THIRD] = start[v.portfolio]
        step(invalid, crank(), 1, error=16)

    def exposed(self, start, dt):
        step = self.step
        step(start, mark(62, 1_200_000), 0, error=21)
        for target in (2_000_000, 500_000, 1_000_000):
            state = step(start, mark(63, target), 1)
            for slot in (1, 2, 3, 3+dt, 3+2*dt):
                state = step(state, crank(), slot)
            # Repeating the exact clock and changing its untrusted hint.
            step(state, crank(hint=0), 3+2*dt)
            step(state, crank(), 3+2*dt-1, error=19)
        for target in (1_500_000, 750_000):
            state = step(start, mark(63, target), 0)
            state = step(state, crank(), 0)
            state = step(state, crank(), dt)
            state = step(state, mark(63, 1_000_000), dt)
            step(state, crank(), 2*dt)


def main():
    global v
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--reference-only", action="store_true")
    args = parser.parse_args()
    load_tests(args.artifacts)
    import initialization_vm as v
    from check_v16_policy import CONTROL
    opening.v = v
    if args.artifacts:
        assert sha256(v.original).hexdigest() == CONTROL
    if args.reference_only:
        if not args.artifacts:
            parser.error("supply --artifacts for a live Rust run")
        suite = Replay(v.original, None)
    else:
        routes, options = recipe()
        image = bundle(routes, **options)
        print("Crank and mark image", len(image), sha256(image).hexdigest(), flush=True)
        suite = Replay(image, v.original)
    suite.run()
    digest = suite.digest.hexdigest()
    print(dict(suite.counts), "transcript", digest)
    if not args.reference_only:
        assert digest == TRANSCRIPT, "Rust observation digest drifted"


if __name__ == "__main__":
    main()
