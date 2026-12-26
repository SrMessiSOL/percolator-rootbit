"""Fixed V16 observation layouts and publication-time checks."""
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_crank as marks
from check_settlement import Transcript, environment, source
from solders.pubkey import Pubkey

FEED = Pubkey.from_bytes(bytes([194]) * 32)
STORE = Pubkey.from_string("HEvSKofvBgfaexv23kMabbYqxasxU3mQ4ibBMEmJWHny")
REFERENCE = "02a8ff0d01f57ee71af8af2a582b2119077e0de549393b39a66d487f56243202"


def recipe():
    routes, options = marks.recipe()
    routes[0] = (5, source(HERE.parent / "src" / "single_crank_v16.root"))
    for tag, name in ((34, "configure_hybrid"), (5, "hybrid_crank"), (5, "pair_crank")):
        routes.append((tag, source(HERE.parent / "src" / (name + "_v16.root"))))
    # Sharing this layout splits a guarded write across two code regions.
    # Keep the frame checker on the exact image used for transaction replay.
    options.update(wire_variants=True, outline=False)
    options["errors"].update({"owner.feed": "IllegalOwner", "custom.49": "IllegalOwner",
                              "custom.50": 29, "custom.51": "InvalidInstructionData",
                              "custom.52": "NotEnoughAccountKeys"})
    return routes, options


def quote(v, price=1_100_000, published=990, owner=STORE):
    data = bytearray(248)
    data[:9] = bytes([96, 179, 69, 66, 128, 129, 73, 117, 1])
    data[138] = 6
    struct.pack_into("<I", data, 143, 4)
    struct.pack_into("<I", data, 148, 1)
    struct.pack_into("<QI", data, 200, 8, published)
    data[216:232] = price.to_bytes(16, "little", signed=True)
    return v.Account(10**8, bytes(data), owner)


def configure(v, asset, feed=FEED, signer=None):
    data = struct.pack("<BHQqBBQQQQBIH", 34, asset, 99_999, -1, 1, 0, 30, 50, 10, 0, 0, 0, 0)
    return v.instruction(data + bytes(feed) + bytes(64), [v.market], [FEED], signed=[signer or v.owner])


def crank(v, assets, feed=None):
    data = struct.pack("<BQB", 5, 99_999, len(assets))
    data += b"".join(struct.pack("<HB", asset, int(i == 0 and feed is not None))
                     for i, asset in enumerate(assets))
    return v.Instruction(v.program, data, [v.Meta(v.other, False, False), v.Meta(v.market, False, True),
                                          v.Meta(marks.THIRD, False, True)] +
                         ([v.Meta(feed, False, False)] if feed else []))


def pairs(v, suite, seed, count):
    for a, b in ((0, count-1), (count-1, 0), (1, count-1)):
        ix = crank(v, [a, b])
        state = suite.run(("prepare", a, b), seed, [
            marks.mark(62, 1_000_000, a), marks.mark(62, 1_000_000, b),
            marks.mark(63, 1_100_010, a), marks.mark(63, 800_009, b),
        ], [v.signer], slot=0)
        after = suite.run(("pair", a, b), state, [ix], slot=1)
        for index, price in ((a, 1_100_010), (b, 800_009)):
            base = 1190 + index * 1797
            assert v.read(after[v.market], base + 537) == price
            assert v.read(after[v.market], base + 553) == 1
        assert v.read(after[v.market], 1021) == v.read(after[marks.THIRD], 9012) == 2
        suite.run(("repeat", a, b), after, [ix], slot=1)
        for j in (a, count, 65535):
            suite.run(("reject", a, b, j), state, [ix, crank(v, [a, j])], slot=1, success=False)


def external(v, suite, seed, asset):
    configure_ix = configure(v, asset)
    feed = quote(v)
    start = {**seed, FEED: feed}
    state = suite.run(("configure", asset), start, [configure_ix], [v.signer], slot=1, unix_ts=1000)
    base = 1190 + asset * 1797
    assert state[v.market].data[base+224:base+256] == bytes(FEED)
    assert v.read(state[v.market], base + 537) == 1_100_000
    ix = crank(v, [asset], FEED)
    missing = v.Instruction(v.program, ix.data, ix.accounts[:3])
    suite.run(("missing", asset), state, [missing], slot=2, unix_ts=1000, success=False)
    suite.run(("undeclared", asset), state, [crank(v, [asset])], slot=2,
              unix_ts=1000, success=False)
    suite.run(("manual", asset), seed, [crank(v, [asset])], slot=1, unix_ts=1000)
    suite.run(("mismatched", asset), start, [missing], slot=1, unix_ts=1000, success=False)
    suite.run(("pair with missing leg", asset), state, [crank(v, [int(asset == 0), asset])],
              slot=1, unix_ts=1000, success=False)
    for name, price, ts, ok in (("same", 1_100_000, 990, True), ("unchanged", 1_100_000, 995, True),
                                ("higher", 1_300_000, 1000, True), ("lower", 870_000, 998, True),
                                ("future", 870_000, 1001, False), ("older", 930_000, 989, False),
                                ("contradiction", 900_000, 990, False)):
        row = {**state, FEED: quote(v, price, ts)}
        after = suite.run((name, asset), row, [ix], slot=2, unix_ts=1000, success=ok)
        if ok:
            assert v.read(after[v.market], base + 537) == price
            assert v.read(after[v.market], base + 344) == ts
            assert v.read(after[v.market], base + 216) == (2 if ts > 990 else 1)
            assert after[FEED] == row[FEED]
            if asset == 0:
                assert v.read(after[v.market], 392) == price
                assert v.read(after[v.market], 416) == ts
    for now in (1020, 1021):
        suite.run(("boundary", asset, now), state, [ix], slot=2, unix_ts=now, success=now == 1020)
    for offset, length in ((0, 8), (8, 1), (143, 4), (148, 4), (200, 8), (208, 4)):
        altered = v.patch(feed, offset, bytes(length))
        suite.run(("format", asset, offset), {**start, FEED: altered}, [configure_ix], [v.signer],
                  slot=1, unix_ts=1000, success=False)
    for i, bad in enumerate((quote(v, 0), quote(v, -10), quote(v, published=969),
                             quote(v, owner=v.owner), v.Account(10**8, bytes(247), STORE))):
        suite.run(("reject", asset, i), {**start, FEED: bad}, [configure_ix], [v.signer],
                  slot=1, unix_ts=1000, success=False)
    for offset in (0, 15, 16, 31):
        wrong = bytearray(bytes(FEED))
        wrong[offset] ^= 1
        key = Pubkey.from_bytes(bytes(wrong))
        suite.run(("bind", asset, offset), start, [configure(v, asset, key)], [v.signer],
                  slot=1, unix_ts=1000, success=False)
        suite.run(("replace", asset, offset), {**state, key: feed}, [crank(v, [asset], key)],
                  slot=2, unix_ts=1000, success=False)
    suite.run(("authority", asset), start, [configure(v, asset, signer=v.other)], [v.peer],
              slot=1, unix_ts=1000, success=False)
    foreign_key = Pubkey.from_bytes(bytes([191]) * 32)
    suite.run(("owner-before-key", asset), {**state, foreign_key: quote(v, owner=v.owner)},
              [crank(v, [asset], foreign_key)], slot=2, unix_ts=1000, success=False)
    suite.run(("key-before-age", asset), {**start, FEED: quote(v, published=969)},
              [configure(v, asset, foreign_key)], [v.signer], slot=1, unix_ts=1000, success=False)
    suite.run(("age-before-answer", asset), {**state, FEED: quote(v, 0, 969)},
              [ix], slot=2, unix_ts=1000, success=False)
    suite.run(("late", asset), start, [configure_ix, ix, crank(v, [1, 1])], [v.signer],
              slot=1, unix_ts=1000, success=False)


def main():
    v, reference_only = environment()
    marks.v = v
    suite = Transcript(v, recipe, reference_only)
    seeds = json.loads(marks.SEEDS.read_text())
    for name, count in (("flat", 3), ("large", 14)):
        seed = marks.deserialize(seeds[name])
        if v.original:
            assert seed == marks.generate(name)
        pairs(v, suite, seed, count)
        for asset in (0, count-1):
            external(v, suite, seed, asset)
    suite.finish(REFERENCE, reference_only)


if __name__ == "__main__":
    main()
