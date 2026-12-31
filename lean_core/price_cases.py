"""Wire controls for signed oracle updates, including old premium debt."""
from dataclasses import replace
from random import Random
from struct import pack, pack_into

from solders.account import Account
from solders.pubkey import Pubkey

from market_model import MAX
from oracle import Call
from position_cases import book
from price_model import CENTER as C


def price_cases(dex, market, owner, other, pid, deposit, now):
    base = Call(pack("<BQ", 4, 1_000_100), (market, owner), (owner,), (market,))

    def sample(name, *, price=None, calls=None, fail=None, auth=owner, status=0, marker=b"MKTP",
               owner_id=pid, length=472, cfg=200 << 32, old=10**6, move=100, age=2,
               oi=(10**6, 10**6), raw=(10**6, 10**6), k=(C, C), rem=(0, 0),
               premium=0, since=2, owed=0):
        m = bytearray(book(dex, now, status=status))
        m[:4] = marker
        m[48:80] = bytes(auth)
        pack_into("<Q", m, 240, move)
        pack_into("<10Q", m, 272, cfg, old, now-age, C+premium, *k, *oi, *raw)
        pack_into("<4Q", m, 424, *rem, now-since, C+owed)
        state = {market: Account(deposit, bytes(m[:length]).ljust(length, b"z"), owner_id),
                 owner: Account(deposit, b"", Pubkey.default()),
                 other: Account(deposit, b"", Pubkey.default())}
        if price is not None:
            calls = [replace(base, data=pack("<BQ", 4, price))]
        return "oracle " + name, calls or [base], fail, state

    yield sample("first", old=0, price=10**12, oi=(0, 0), raw=(0, 0))
    yield sample("no contracts", price=1, oi=(0, 0), raw=(0, 0), owed=44, rem=(45, 19))
    yield sample("flat", price=10**6)
    yield sample("upper step", price=1_010_000)
    yield sample("lower first step", price=995_000, age=1)
    yield sample("one basis point", price=1_000_100, age=1, move=1)
    yield sample("residue long", oi=(13, 100), raw=(93, 70), rem=(92, 97))
    yield sample("residue short", oi=(41, 101), raw=(99, 102), rem=(0, 8), price=999_908)
    yield sample("cross down", owed=10**14)
    yield sample("cross up", price=999_900, owed=-10**14)
    yield sample("pay positive", price=999_900, owed=10**14)
    yield sample("pay negative", owed=-10**14)
    yield sample("clamp positive", owed=10**17)
    yield sample("clamp negative", owed=-(10**17))
    yield sample("first partial", age=1, price=1_004_999, owed=10**15)
    yield sample("zero move room", price=1_010_000, owed=10**14)
    yield sample("fade from trade", cfg=(80 << 32)+(100 << 48), premium=8*10**9, age=20, since=15)
    yield sample("fade before mark", cfg=(10 << 32)+(100 << 48), premium=-10**9, age=5, since=55)
    yield sample("expired premium", cfg=(10 << 32)+(10 << 48), premium=10**9, age=5, since=55)
    yield sample("count limit", age=850000, since=900000, premium=-10**10)
    yield sample("future premium", since=-1, age=3600, premium=10**10)
    yield sample("wide remainder", old=10**12, price=999_999_999_999, oi=(10**11, 10**11),
                 raw=(10**12+1, 10**12+3), owed=10**13)
    yield sample("notional limit", price=10**12, old=10**12, oi=(10**11, 0))
    yield sample("first slot over", price=1_005_001, age=1, fail=0)
    yield sample("down over", price=989_999, fail=0)
    yield sample("same slot before price", price=0, age=0, fail=0)
    yield sample("future slot", age=-1, fail=0)
    yield sample("zero", price=0, fail=0)
    yield sample("high", price=10**12+1, fail=0)
    yield sample("cap", price=10**12, old=10**12, oi=(0, 10**11+1), fail=0)
    yield sample("long overflow", k=(MAX, C), fail=0)
    yield sample("short underflow", k=(C, 1), fail=0)
    yield sample("signature", calls=[replace(base, signed=())], fail=0)
    yield sample("authority", auth=other, fail=0)
    yield sample("inactive", status=1, fail=0)
    yield sample("resolved", status=2, fail=0)
    yield sample("wrong owner", owner_id=other, fail=0)
    yield sample("wrong size", length=471, fail=0)
    yield sample("marker", marker=b"MKTA", fail=0)
    yield sample("writable", calls=[replace(base, writable=())], fail=0)
    yield sample("short input", calls=[replace(base, data=base.data[:-1])], fail=0)
    yield sample("long input", calls=[replace(base, data=base.data+b"x")], fail=0)
    yield sample("missing signer", calls=[replace(base, keys=(market,), signed=())], fail=0)
    yield sample("extra", calls=[replace(base, keys=(market, owner, other))], fail=0)
    yield sample("duplicate", calls=[replace(base, keys=(market, market), signed=(market,))], fail=0)
    yield sample("late repeat", calls=[base, base], fail=1)
    rng = Random(516)
    for i in range(40):
        oi = tuple(rng.randrange(1, 10**11) for _ in range(2))
        raw = tuple(rng.randrange(10**11, 10**13) for _ in range(2))
        residue = tuple(rng.randrange(n) for n in raw)
        yield sample(f"mixed {i}", oi=oi, raw=raw, rem=residue,
                     cfg=(90 << 32) + (rng.randrange(1, 65536) << 48),
                     age=rng.randrange(2, 720010), since=rng.randrange(1, 900000),
                     price=rng.randrange(990000, 1010001), premium=rng.randint(-10**9, 10**9),
                     owed=rng.randint(-10**15, 10**15))
