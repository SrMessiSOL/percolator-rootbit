"""Signed arity, collateral and atomicity checks for direct trading."""
from dataclasses import replace
from struct import pack, pack_into

from solders.account import Account
from solders.pubkey import Pubkey

from market_model import MAX


def paired_cases(opening, now):
    _, (one,), _, initial = opening
    dex, bid, ask, buyer, seller, first = one.keys
    second = Pubkey.new_unique()
    original = initial[first]

    def patch(state, key, offset, value):
        previous = state[key]
        data = bytearray(previous.data)
        if isinstance(value, int):
            pack_into("<Q", data, offset, value)
        else:
            data[offset:offset+len(value)] = value
        state[key] = Account(previous.lamports, bytes(data), previous.owner)

    def trial(name, calls, failure=None, *changes):
        state = {**initial, second: original}
        patch(state, second, 8, 2)
        for change in changes:
            patch(state, *change)
        return "paired " + name, calls, failure, state

    def pair(x, y, *, reverse=False, reduce=0, price=0):
        keys = (dex, ask, bid, seller, buyer) if reverse else one.keys[:5]
        return replace(one, keys=(*keys, first, second), writable=(*one.writable, second),
                       data=pack("<BBBQQBBQQ", 11, reduce, reduce, x, 0, reduce, reduce, y, price))

    empty = replace(one, keys=one.keys[:5], writable=(bid, ask), data=b"\x0b")
    both = pair(1000, 1000)
    close = pair(1000, 1000, reverse=True, reduce=1)
    yield trial("zero markets", [empty])
    yield trial("zero ignores orders", [replace(empty, data=both.data)])
    yield trial("dormant margins", [empty], None, (bid, 208, pack("<3Q", 7, 9, 4)),
                (bid, 880, pack("<3Q", 2, 2, 1)), (ask, 112, 110))
    yield trial("zero overflow", [empty], 0, (ask, 208, MAX), (ask, 880, 1))
    yield trial("zero after open", [both, empty], 1)
    yield trial("zero missing owner", [replace(empty, keys=empty.keys[:-1])], 0)
    # The exact two-market opening previously counted as a disagreement.
    yield trial("open", [both])
    yield trial("unused suffix", [replace(both, data=both.data+b"\xff"*18)])
    yield trial("both look only", [pair(0, 0)])
    yield trial("second look only", [pair(1000, 0)])
    yield trial("look after trade", [both, pair(0, 0)])
    yield trial("increase both", [both, pair(1, 500)])
    yield trial("increase second", [both, pair(0, 300)])
    yield trial("reduce both", [both, pair(7, 992, reverse=True, reduce=1)])
    yield trial("close both", [both, close])
    refreshes = [replace(both, keys=(dex, owner, first, second), signed=(),
                         writable=(owner, first, second), data=b"\x0a") for owner in (bid, ask)]
    yield trial("refresh both and close", [both, *refreshes, close])
    yield trial("refresh and abort", [both, *refreshes, close, empty, close], 5)
    yield trial("close and open elsewhere", [pair(1000, 0), pair(1000, 997, reverse=True)])
    yield trial("close and reopen", [both, close, pair(500, 339)])
    yield trial("close one", [both, pair(1000, 200, reverse=True, reduce=1)])
    yield trial("flip first", [both, pair(2000, 500, reverse=True)])
    yield trial("separate directions", [both, pair(2000, 0, reverse=True), pair(33, 25)])
    yield trial("first funds second", [both, pair(1000, 3000, reverse=True)], None,
                (bid, 104, 76), (ask, 104, 76))
    yield trial("second funds first", [both, pair(3000, 1000, reverse=True)], None,
                (bid, 104, 76), (ask, 104, 76))
    yield trial("varied marks", [pair(311, 609, price=1_234_567), pair(91, 382, reverse=True)], None,
                (second, 280, 1_234_567), (second, 208, 937), (second, 216, 320),
                (first, 304, 2**62+17), (second, 312, 2**62-12))
    yield trial("rounding and minimum", [pair(1, 2), pair(2, 5)], None, (first, 256, 2), (second, 256, 3))
    yield trial("two stale only checks", [pair(0, 0)], None, (second, 288, now-101))
    yield trial("ignored stale empty", [pair(1000, 0)], None, (second, 288, now-101))
    yield trial("stale second", [both], 0, (second, 288, now-101))
    yield trial("insufficient aggregate", [both], 0, (ask, 104, 75))
    yield trial("late aggregate", [both, pair(0, 1)], 1, (bid, 104, 76))
    yield trial("late reduce", [both, pair(999, 1001, reverse=True, reduce=1)], 1)
    yield trial("late price", [both, close, pair(10, 1, price=10**12+1)], 2)
    yield trial("late cap", [both], 0, (second, 248, 999))
    yield trial("reversed ids", [both], 0, (first, 8, 3))
    yield trial("duplicate ids", [both], 0, (second, 8, 1))
    yield trial("foreign exchange", [both], 0, (second, 16, bytes(buyer)))
    yield trial("seller does not sign", [replace(both, signed=(buyer,))], 0)
    yield trial("second read only", [replace(both, writable=one.writable)], 0)
    for width in (1, 18, 19, 36):
        yield trial(f"short two orders {width}", [replace(both, data=both.data[:width])], 0)
    for width in (1, 18):
        yield trial(f"short one order {width}", [replace(one, data=both.data[:width])], 0)
    yield trial("one ignores second", [replace(one, data=both.data)])
