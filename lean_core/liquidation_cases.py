"""Signed selector 12 histories over reversed physical slots and ordered accounts."""
from dataclasses import replace
from struct import pack_into

from solders.account import Account
from solders.pubkey import Pubkey

from market_model import MAX
from oracle import Call
from position_cases import book, leg


def liquidation_cases(dex, market, pfl, owner, other, pid, deposit, now):
    keys = [market] + [Pubkey.new_unique() for _ in range(7)]
    neutral = 2**62

    def sample(name, *specs, capital=1, fail=None, places=None, tail=None, after=(), readonly=False, dormant=()):
        p = bytearray(904)
        pack_into("<4s4x32s32s32s4Q", p, 0, b"PFLO", bytes(dex), bytes(owner), bytes(other),
                  capital, 911, 912, 913)
        for i in range(8):
            p[136+i*96:208+i*96] = bytes(2) + b"\x96"*70
        state = {dex: Account(deposit, b"PDEX"+bytes(76), pid)}
        for n, spec in enumerate(specs):
            args = dict(spec)
            side = args.pop("side", 1)
            qty = args.pop("qty", 1000)
            index = args.pop("index", neutral-10**8)
            held = args.pop("lock", 8)
            lending = args.pop("lending", 0)
            gain = args.pop("gain", 0)
            buffer = args.pop("buffer", 50)
            other_oi = args.pop("opposite", 1000)
            other_units = args.pop("other_units", 1000)
            mid = args.pop("mid", n+1)
            key = args.pop("key", keys[n])
            lent = args.pop("lent", 1)
            insurance = args.pop("insurance", 2)
            spot = 136 + 96*(places[n] if places else 7-n)
            p[spot:spot+96] = leg(key, side=side, raw=qty, mid=mid, lock=held, gain=gain)
            m = bytearray(book(dex, now, side=side, **args))
            pack_into("<H", m, 6, lending)
            pack_into("<Q", m, 8, mid)
            pack_into("<Q", m, 304 if side == 1 else 312, index)
            opposite = 328 if side == 1 else 320
            pack_into("<Q", m, opposite, other_oi)
            pack_into("<Q", m, opposite+16, other_units)
            pack_into("<Q", m, 368, insurance)
            pack_into("<QQ", m, 384, lent, buffer)
            state[keys[n]] = Account(deposit, bytes(m), pid)
        for i, amount in enumerate(dormant):
            pack_into("<Q", p, 208+96*i, amount)
        state[pfl] = Account(deposit, bytes(p), pid)
        books = tuple(keys[:len(specs)]) if tail is None else tuple(tail)
        call = Call(bytes([12]), (dex, pfl, *books), (), (pfl,) if readonly else (pfl, *books))
        calls = [call] + [replace(call, data=bytes([tag]), keys=(dex, pfl, *books[:count]),
                                  writable=(pfl, *books[:count])) for tag, count in after]
        return "liquidate " + name, calls, fail, state

    yield sample("empty", fail=0)
    yield sample("exactly solvent", {}, capital=2, fail=0)
    yield sample("healthy stale", dict(last=now-101), capital=2, fail=0)
    yield sample("one atom short", {})
    yield sample("dormant sums", {}, dormant=(2, 3))
    yield sample("dormant overflow", {}, dormant=(MAX, 1), fail=0)
    yield sample("late stale before dormant overflow", dict(last=now-101), dormant=(MAX, 1), fail=0)
    yield sample("zero gain lending overflow", dict(lending=10000, pool=MAX-7), fail=0)
    yield sample("wind down after buffer", dict(buffer=1))
    yield sample("empty buffer", dict(buffer=0))
    yield sample("short", dict(side=2))
    yield sample("last young", dict(last=now-100))
    yield sample("stale", dict(last=now-101), fail=0)
    yield sample("price missing", dict(price=0), fail=0)
    yield sample("resolved", dict(status=2), fail=0)
    yield sample("wind down stale", dict(status=1, last=now-101))
    yield sample("repay insurance from buffer", dict(lent=12))
    yield sample("prior cut", dict(oi=601, raw=1100, qty=333, lock=1))
    yield sample("threshold", dict(oi=1001, raw=1001, other_units=1000, opposite=1000))
    yield sample("too far", dict(oi=1001, raw=1001, other_units=1001, opposite=1000))
    yield sample("unpaid gain", dict(index=neutral-2*10**8, gain=10))
    yield sample("no interest", dict(oi=0, raw=1000))
    yield sample("lock overflow", dict(pool=MAX), fail=0)
    yield sample("pool before stale", dict(pool=MAX-7, last=now-101), fail=0)
    yield sample("buffer overflow", dict(pool=MAX-8), fail=0)
    yield sample("missing count", dict(legs=0), fail=0)
    yield sample("counterparty short", dict(opposite=999), fail=0)
    yield sample("borrow before pool", dict(insurance=MAX, lent=1), fail=0)
    yield sample("later gain rescued first", {}, {}, dict(index=neutral+10**7, pool=50))
    yield sample("later gain rescued all", {}, dict(index=neutral+10**7, pool=50), fail=0)
    yield sample("keep flat", {}, dict(side=0, qty=0, lock=0, gain=1, status=1))
    yield sample("clear flat", {}, dict(side=0, qty=0, lock=0))
    yield sample("wrong key late", {}, dict(key=other), fail=0)
    yield sample("validation before stale", dict(last=now-101), dict(key=other), fail=0)
    yield sample("late stale rollback", {}, dict(last=now-101), fail=0)
    yield sample("wrong order", {}, {}, tail=keys[1::-1], fail=0)
    yield sample("missing market", {}, tail=(), fail=0)
    yield sample("duplicate market", {}, {}, tail=[market, market], fail=0)
    yield sample("readonly", {}, readonly=True, fail=0)
    yield sample("recover empty", {}, after=[(10, 0)])
    yield sample("recover survivor", {}, {}, capital=2, after=[(10, 1)])
    yield sample("rollback after recovery", {}, after=[(10, 0), (12, 0)], fail=2)
    for n in range(1, 9):
        yield sample(f"{n} reversed", *[dict(side=1+i%2) for i in range(n)],
                     places=list(reversed(range(n))), capital=n-1)
