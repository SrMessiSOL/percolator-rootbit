"""Independent wire fixtures for settlement, multi-market risk checks and claims."""
from dataclasses import replace
from struct import pack, pack_into

from solders.account import Account
from solders.pubkey import Pubkey

from market_model import MAX, updated
from oracle import Call


def leg(market, side=1, raw=1000, gain=0, mm=8, im=38, lock=8, k=2**62, mid=1):
    return pack("<BBHIQ32s6Q", 1, side, 0x1234, 0x456789AB, mid, bytes(market),
                raw, k, gain, mm, im, lock)


def book(dex, now, *, status=0, oi=1000, raw=1000, price=1_000_000, last=None, side=1,
         legs=1, pool=9, gains=17, mask=0, num=9, den=17, minimum=1):
    m = bytearray(456)
    pack_into("<4sB3xQ32s", m, 0, b"MKTP", status, 1, bytes(dex))
    for i, off in enumerate((80, 112, 144)):
        if mask & (1 << i):
            m[off+31] = 1
    pack_into("<2Q", m, 208, 380, 80)
    pack_into("<5Q", m, 256, minimum, 100, 0, price, now if last is None else last)
    pack_into("<2Q", m, 304, 2**62 if side == 1 else 100, 2**62 if side != 1 else 200)
    shift = 0 if side == 1 else 8
    pack_into("<Q", m, 320+shift, oi)
    pack_into("<Q", m, 336+shift, raw)
    pack_into("<9Q", m, 352, legs, pool, 2, gains, 1, 3, 4, num, den)
    return bytes(m)


def position_cases(dex, market, portfolio, pid, balance, now):
    def account(data, owner=pid):
        return Account(balance, bytes(data), owner)

    def pair(m, row, place=7, *, free=40, locked=8, mm=8, im=38):
        data = bytearray(904)
        pack_into("<4s4x32s", data, 0, b"PFLO", bytes(dex))
        pack_into("<4Q", data, 104, free, locked, mm, im)
        for i in range(8):
            j = 136 + i * 96
            data[j:j+96] = row if i == place else bytes(2) + b"\xab" * 94
        return {market: account(m), portfolio: account(data)}

    keys = market, portfolio
    clear = Call(b"\x0d", keys, (), keys)
    resolve = Call(b"\x10", (market,), (), (market,))
    claim = replace(clear, data=bytes([17, 7]))
    m = book(dex, now, status=1)
    resolved = book(dex, now, status=2, legs=0, raw=0, oi=0)
    flat = leg(market, 0, 0, 17, 0, 0, 0)
    for i in range(8):
        side = 1 + i % 2
        source = book(dex, now, status=1, side=side)
        payout = replace(claim, data=bytes([17, i]))
        state = pair(source, leg(market, side, gain=17), i)
        yield f"release lock {i}", [clear], None, state
        yield f"close resolve claim {i}", [clear, resolve, payout], None, state
        yield f"repeat claim rollback {i}", [clear, resolve, payout, payout], 3, state
        yield f"clear no gain {i}", [clear], None, pair(source, leg(market, side), i)
        yield f"final claim mask {i}", [claim], None, pair(
            book(dex, now, status=2, mask=i, num=1, den=3), flat)

    yield "active dust", [clear], None, pair(book(dex, now, oi=1), leg(market, raw=999))
    yield "partial cut", [clear], None, pair(book(dex, now, status=1, oi=3), leg(market, raw=667))
    yield "wide floor", [clear], None, pair(book(dex, now, status=1, oi=MAX-1, raw=MAX),
                                            leg(market, raw=MAX))
    yield "flat gain and remaining claims", [claim], None, pair(
        book(dex, now, status=2, gains=18), flat)
    yield "zero denominator", [claim], None, pair(book(dex, now, status=2, den=0), flat)
    yield "wide payout", [claim], None, pair(book(
        dex, now, status=2, num=MAX-1, den=MAX, pool=MAX-1, gains=MAX),
        leg(market, 0, 0, MAX, 0, 0, 0), free=1)
    yield "first matching id", [clear], 0, pair(m, leg(market, mid=2))
    first = pair(m, leg(market))
    data = bytearray(first[portfolio].data)
    data[136:232] = leg(dex)
    yield "first id wrong public key", [clear], 0, {**first, portfolio: account(data)}
    for label, change in (("market owner", {market: account(m, Pubkey.default())}),
                          ("market size", {market: account(m[:-1])}),
                          ("portfolio size", {portfolio: account(first[portfolio].data[:-1])}),
                          ("portfolio magic", {portfolio: account(bytes(904))})):
        yield "clear " + label, [clear], 0, {**first, **change}
    for label, record, row in (
        ("active", book(dex, now), leg(market)), ("resolved", resolved, leg(market)),
        ("different key", m, leg(dex)), ("flat", m, flat), ("stale", m, leg(market, k=3)),
        ("leg count", updated(m, 352, 0), leg(market)),
        ("raw underflow", m, leg(market, raw=1001)),
        ("interest underflow", updated(m, 336, 0), leg(market)),
    ):
        yield "clear " + label, [clear], 0, pair(record, row)
    for arg in (dict(free=MAX), dict(locked=7), dict(mm=7), dict(im=37)):
        yield "clear total " + next(iter(arg)), [clear], 0, pair(m, leg(market), **arg)
    for label, record, row in (
        ("unresolved", m, flat), ("missing", resolved, bytes(96)),
        ("wrong market", resolved, leg(dex)), ("open", resolved, leg(market)),
        ("different dex", book(market, now, status=2), flat),
        ("short pool", updated(resolved, 360, 8), flat),
        ("short gains", updated(resolved, 376, 16), flat),
        ("raw", resolved, updated(flat, 48, 1)), ("lock", resolved, updated(flat, 88, 1)),
        ("overflow residual", updated(resolved, 400, MAX), flat),
        ("overflow payout", book(dex, now, status=2, num=MAX, den=1), flat),
    ):
        yield "claim " + label, [claim], 0, pair(record, row)
    yield "overflow capital", [claim], 0, pair(resolved, flat, free=MAX)
    yield "unknown place", [replace(claim, data=bytes([17, 8]))], 0, pair(resolved, flat)
    for action, base in ((clear, first), (claim, pair(resolved, flat))):
        for label, changed in (
            ("alias", replace(action, keys=(market, market), writable=(market,))),
            ("suffix", replace(action, data=action.data + b"x")),
            ("market readonly", replace(action, writable=(portfolio,))),
            ("portfolio readonly", replace(action, writable=(market,))),
            ("missing key", replace(action, keys=(market,))),
        ):
            yield f"{action.data[0]} {label}", [changed], 0, base


def active_cases(case, market, other, pid, balance, now):
    """Build from the exact-margin deposit fixture, without sharing model logic."""
    _, (withdraw,), _, state = case
    dex, portfolio, owner, *_ = withdraw.keys
    base = book(dex, now)

    def account(data, program=pid):
        return Account(balance, bytes(data), program)

    def scenario(name, records, places, *, fail=None, trailing=None, capital=40,
                 locked=8, initial=38, repeat=False):
        data = bytearray(state[portfolio].data[:136] + bytes(768))
        pack_into("<4Q", data, 104, capital, locked, locked, initial)
        for index, row in places.items():
            data[136 + index*96:232 + index*96] = row
        before = {**state, **records, portfolio: account(data)}
        tail = tuple(records) if trailing is None else trailing
        call = replace(withdraw, keys=withdraw.keys+tail)
        return name, ([call, call] if repeat else [call]), fail, before

    # The old counterexample was the last long. Include each other place,
    # both indices, repeated withdrawals and reversed lookup order.
    for i in range(8):
        side = 1 if i % 2 else 2
        yield scenario(f"settled place {i}", {market: account(book(dex, now, side=side))},
                       {i: leg(market, side)})
    markets = [Pubkey.new_unique() for _ in range(8)]
    records = {key: account(book(dex, now, side=1+i%2)) for i, key in enumerate(markets)}
    rows = {i: leg(key, 1+i%2) for i, key in enumerate(markets)}
    yield scenario("eight positions reversed", records, rows,
                   trailing=tuple(reversed(markets)), locked=64, initial=304, capital=250)
    yield scenario("eight positions final stale", records, {**rows, 7: leg(markets[7], 2, k=1)},
                   fail=0, locked=64, initial=304, capital=250)
    yield scenario("eight positions short capital", records, rows, fail=0,
                   locked=64, initial=304, capital=249)
    yield scenario("missing one market", records, rows, fail=0,
                   trailing=tuple(markets[1:]), locked=64, initial=304, capital=250)
    yield scenario("two calls roll back", {market: account(base)}, {7: leg(market)}, fail=1, repeat=True)
    yield scenario("cut rounded twice", {market: account(book(dex, now, oi=333))},
                   {5: leg(market, raw=997, mm=4, im=14)})
    yield scenario("cut no interest", {market: account(book(dex, now, oi=0))},
                   {5: leg(market, mm=1, im=1)})
    yield scenario("zero raw basis", {market: account(book(dex, now, raw=0))},
                   {5: leg(market, mm=1, im=1)})
    yield scenario("zero units", {market: account(base)}, {5: leg(market, raw=0, mm=0, im=0)})
    yield scenario("minimum", {market: account(book(dex, now, minimum=100))},
                   {5: leg(market, mm=100, im=100, lock=100)}, locked=100, initial=100)
    yield scenario("long contract cut wide", {market: account(book(dex, now, oi=MAX-1, raw=MAX))},
                   {5: leg(market, mm=9, im=39, lock=9)}, locked=9, initial=39)
    yield scenario("wide value overflow", {market: account(book(dex, now, price=MAX))},
                   {5: leg(market, raw=MAX)}, fail=0)
    for label, wrong in (
        ("unsettled", leg(market, k=1)), ("mm", leg(market, mm=7)),
        ("im", leg(market, im=37)), ("short lock", leg(market, lock=7)),
    ):
        yield scenario("leg " + label, {market: account(base)}, {3: wrong}, fail=0)
    for label, record in (
        ("owner", account(base, Pubkey.default())), ("size", account(base[:-1])),
        ("marker", account(bytes(456))), ("zero price", account(book(dex, now, price=0))),
        ("stale", account(book(dex, now, last=now-101))), ("absent", None),
    ):
        yield scenario("trailing " + label, {market: record}, {7: leg(market)}, fail=0)
    for label, opts in (
        ("freshness equality", dict(last=now-100)), ("future mark", dict(last=now+1)),
        ("wind-down stale", dict(status=1, last=0)),
    ):
        yield scenario(label, {market: account(book(dex, now, **opts))}, {7: leg(market)})

    # The first matching record ends a lookup. Reject a short ABI record
    # encountered before a match, even for an unrelated key.
    for label, tail, error in (
        ("bad unused record", (other, market), None),
        ("absent match", (other,), 0),
        ("fixed alias before", (owner, market), 0),
        ("fixed alias after", (market, owner), None),
        ("duplicate before", (other, other, market), 0),
        ("duplicate after", (market, market), None),
    ):
        yield scenario(label, {market: account(base)}, {7: leg(market)}, fail=error, trailing=tail)
    yield scenario("no lookup even with aliases", {}, {}, trailing=(owner, owner))
    junk = tuple(Pubkey.new_unique() for _ in range(19))
    yield scenario("twentieth record", {market: account(base)}, {7: leg(market)},
                   trailing=junk + (market,))
