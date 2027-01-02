"""Signed multi-market refresh controls and failure atomicity."""
from dataclasses import replace
from struct import pack, pack_into

from solders.account import Account
from solders.pubkey import Pubkey

from market_model import MAX
from oracle import Call
from position_cases import leg, book


def refresh_cases(dex, market, pfl, owner, other, pid, deposit, now):
    keys = [market] + [Pubkey.new_unique() for _ in range(7)]
    neutral = 2**62

    def sample(name, *positions, places=None, balance=40, change=None, tail=None, fail=None,
               writable=None, repeat=False, prefix=(), mismatch=False, tag=b"\x0a"):
        p = bytearray(904)
        pack_into("<4s4x32s32s32x4Q", p, 0, b"PFLO", bytes(other if mismatch else dex),
                  bytes(owner), balance, 995, 996, 997)
        for i in range(8):
            p[136+i*96:232+i*96] = b"\x00\x00" + b"\x84"*70 + bytes(24)
        accounts = {dex: Account(deposit, b"PDEX"+bytes(76), pid)}
        for n, options in enumerate(positions):
            opts = dict(options)
            mkt = keys[n]
            side = opts.pop("side", 1)
            mid = opts.pop("mid", n+1)
            qty = opts.pop("qty", 1000)
            gain = opts.pop("gain", 0)
            index = opts.pop("entry", neutral)
            lock = opts.pop("lock", 8)
            limit = opts.pop("limit", 0)
            dexkey = opts.pop("dex", dex)
            book_side = 1 if side == 1 else 2
            actual = opts.pop("index", neutral)
            wrong_key = opts.pop("key", mkt)
            row_id = opts.pop("row_id", mid)
            stored = leg(wrong_key, side=side, raw=qty, mid=row_id, lock=lock, gain=gain, k=index)
            offset = 136 + 96*(places[n] if places else n)
            p[offset:offset+96] = stored
            data = bytearray(book(dexkey, now, side=book_side, **opts))
            data[48:80] = bytes(owner)
            pack_into("<H", data, 6, limit)
            pack_into("<Q", data, 8, mid)
            pack_into("<Q", data, 240, 100)
            pack_into("<Q", data, 296, neutral)
            pack_into("<2Q", data, 304, neutral, neutral)
            pack_into("<Q", data, 448, neutral)
            pack_into("<Q", data, 304 if side == 1 else 312, actual)
            accounts[mkt] = Account(deposit, bytes(data), pid)
        accounts[pfl] = Account(deposit, bytes(p), pid)
        if change:
            change(accounts)
        trailing = tuple(keys[:len(positions)]) if tail is None else tuple(tail)
        call = Call(tag, (dex, pfl, *trailing), (), writable if writable is not None else (pfl, *trailing))
        return "refresh " + name, [*prefix, *([call]*2 if repeat else [call])], fail, accounts

    win = dict(index=neutral+10**8, gains=0, pool=10)
    lose = dict(index=neutral-10**8, gains=0, pool=0)
    def dirty(value):
        def write(state):
            data = bytearray(state[pfl].data)
            pack_into("<3Q", data, 880, 19, 23, value)
            state[pfl] = Account(deposit, bytes(data), pid)
        return write

    yield sample("empty")
    yield sample("inactive totals", {}, change=dirty(29))
    yield sample("inactive overflow", win, change=dirty(MAX), fail=0)
    yield sample("one", {})
    yield sample("stale still settles", dict(last=now-200))
    yield sample("resolved", dict(status=2))
    yield sample("wind down waits", dict(status=1, gain=8))
    yield sample("cut long", dict(oi=301, raw=1001))
    yield sample("cut short", dict(oi=100, raw=1000, side=2))
    yield sample("zero units", dict(qty=0, lock=2))
    yield sample("zero contracts", dict(oi=0, raw=1000, minimum=6))
    yield sample("net before cash", dict(lose, gain=7, gains=7))
    yield sample("claim in part", dict(pool=8, gains=10, gain=7))
    yield sample("insurance loan", dict(pool=8, gains=9, gain=9, limit=10000))
    yield sample("unpaid flat", dict(side=0, qty=0, gain=8))
    yield sample("clear flat", dict(side=0, qty=0, gain=4, gains=4))
    yield sample("locked partial", dict(lock=1), balance=2)
    yield sample("payer last", lose, win, balance=0, places=[6, 1])
    yield sample("order matters", dict(lock=1), dict(lock=0), balance=4, places=[7, 0])
    yield sample("repeat", win, lose, repeat=True)
    yield sample("wide products", dict(qty=10**12, raw=10**12, oi=10**12, price=10**9,
                                        index=neutral+10**10, gains=0))
    for i in range(8):
        yield sample(f"place {i}", win if i % 2 == 0 else dict(lose, side=2), places=[i])
    for n in range(2, 9):
        rows = [win if i % 2 == 0 else dict(lose, side=2) for i in range(n)]
        yield sample(f"{n} in reverse", *rows, places=list(reversed(range(n))), repeat=True)
    oracle = Call(pack("<BQ", 4, 1_000_500), (market, owner), (owner,), (market,))
    yield sample("after oracle", dict(last=now-1), prefix=[oracle])
    yield sample("after oracle rollback", dict(last=now-1), tail=(), prefix=[oracle], fail=1)
    yield sample("debt", lose, balance=1, fail=0)
    yield sample("market count", {}, tail=(), fail=0)
    yield sample("extra market", tail=[market], fail=0)
    yield sample("repeated market", {}, {}, tail=[market, market], fail=0)
    yield sample("reversed accounts", {}, {}, tail=[keys[1], market], fail=0)
    yield sample("zero id", dict(mid=0), fail=0)
    yield sample("wrong row", dict(row_id=2), fail=0)
    yield sample("wrong key", dict(key=other), fail=0)
    yield sample("wrong exchange", dict(dex=other), fail=0)
    yield sample("wrong portfolio", {}, mismatch=True, fail=0)
    yield sample("missing writer", {}, writable=(pfl,), fail=0)
    yield sample("read only portfolio", {}, writable=(market,), fail=0)
    yield sample("extra bytes", {}, tag=b"\x0a\x00", fail=0)
    yield sample("late wrong key", win, dict(key=other), fail=0)
    yield sample("free overflow", win, balance=MAX, fail=0)
    yield sample("late debt", win, dict(lose, index=neutral-10**10), balance=0, fail=0)
    yield sample("large notional", dict(qty=MAX, price=MAX), fail=0)
    for name, length, auth in (("owner", 472, other), ("short", 471, pid), ("long", 473, pid)):
        def change(state):
            data = state[keys[1]].data[:length].ljust(length, b"x")
            state[keys[1]] = Account(deposit, data, auth)
        yield sample("second "+name, win, lose, change=change, fail=0)


def linked_cases(opening, now):
    """A real fill changes both books before price discovery and settlement."""
    _, (trade,), _, initial = opening
    dex, bid, ask, buyer, seller, market = trade.keys
    original = initial[market]
    data = bytearray(original.data)
    data[48:80] = bytes(buyer)
    pack_into("<Q", data, 288, now-1)
    state = {**initial, market: Account(original.lamports, bytes(data), original.owner)}
    long = Call(bytes([10]), (dex, bid, market), (), (bid, market))
    short = Call(bytes([10]), (dex, ask, market), (), (ask, market))
    for label, price, loser, winner in (("up", 1_001_000, short, long), ("down", 999_000, long, short)):
        mark = Call(pack("<BQ", 4, price), (market, buyer), (buyer,), (market,))
        yield f"session {label} price first", [mark, trade, short, long], None, state
        ready = [trade, mark, loser, winner]
        yield f"session {label} settle", ready, None, state
        yield f"session {label} refill", [*ready, trade], None, state
        yield f"session {label} late rollback", [*ready, trade, mark], 5, state
