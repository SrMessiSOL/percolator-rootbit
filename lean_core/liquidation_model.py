"""Model the Lean liquidation as a batch of positions with unbounded integers."""
from struct import pack_into

from market_model import MAX, valid, word
from position_model import split_legs
from refresh_model import bounded, settle


def backing(portfolio, markets):
    """Count each liquid balance once, including actual locks, never margin caches."""
    held = sum(word(leg, 88) for leg in split_legs(portfolio))
    reserves = sum(word(m, off) for m in markets for off in (360, 368, 392))
    return word(portfolio, 104) + held + reserves


def close(market, position, row, slot):
    if market[4] != 1 and (market[4] or not word(market, 280)
                           or word(market, 288) + word(market, 264) < slot):
        raise ArithmeticError
    cover = min(position.debt, word(market, 392))
    left = word(market, 392) - cover
    position.collect(cover)
    own, opposite = (320, 328) if row[1] == 1 else (328, 320)
    contracts, units = word(market, own), word(market, own + 16)
    size = word(row, 48)
    closed = size if units <= contracts else size*contracts//units
    remaining = bounded(contracts - closed)
    raw = bounded(units - size)
    threshold = remaining * 1000 & MAX
    too_far = raw > threshold or (remaining and word(market, opposite + 16) > threshold)
    active = market[4] == 0 and left and not (contracts and too_far)
    if not active and market[4] == 0:
        pack_into("<Q", market, 456, slot)
    market[4] = 0 if active else 1
    pack_into("<Q", market, 392, left)
    pack_into("<Q", market, 352, bounded(word(market, 352) - 1))
    pack_into("<Q", market, own, remaining)
    pack_into("<Q", market, own + 16, raw)
    if active:
        pack_into("<Q", market, opposite, bounded(word(market, opposite) - closed))
    row[:] = bytes(96)


def liquidate(call, state, pid, writable, slot):
    if call.data != bytes([12]) or not 2 <= len(call.keys) <= 10 or len(set(call.keys)) != len(call.keys):
        return None
    dex, portfolio, *markets = call.keys
    if not (set(call.keys[1:]) <= writable and valid(state[dex], pid, 80, b"PDEX")
            and valid(state[portfolio], pid, 904, b"PFLO") and state[portfolio].data[8:40] == bytes(dex)):
        return None
    p = bytearray(state[portfolio].data)
    rows = split_legs(p)
    by_id = {word(row, 8): i for i, row in enumerate(rows) if row[0]}
    if len(markets) != sum(bool(row[0]) for row in rows) or len(markets) != len(by_id):
        return None

    staged = []
    previous = 0
    try:
        for key in markets:
            if not valid(state[key], pid, 472, b"MKTP"):
                return None
            market = bytearray(state[key].data)
            mid = word(market, 8)
            if mid <= previous or mid not in by_id or market[16:48] != bytes(dex):
                return None
            previous = mid
            row = rows[by_id[mid]]
            if row[16:48] != bytes(key):
                return None
            staged.append((key, market, row, settle(market, row, by_id[mid])))

        free = bounded(word(p, 104) + sum(q.released for _, _, _, q in staged))
        if free >= min(MAX, sum(q.debt for _, _, _, q in staged)):
            return None
        changes = {}
        for key, market, row, position in staged:
            paid = min(position.debt, free)
            free -= paid
            position.debt -= paid
            position.collect(paid)
            if position.debt:
                close(market, position, row, slot)
            elif not (row[1] or word(row, 48) or position.unpaid or position.lock):
                row[:] = bytes(96)
            else:
                pack_into("<5Q", row, 56, position.entry, position.unpaid, position.mm, position.im, position.lock)
            pack_into("<4Q", market, 360, position.pool, position.insurance, position.gains, position.lent)
            changes[key] = bytes(market)
        assert free == 0
        totals = [bounded(sum(word(row, off) for row in rows)) for off in (88, 72, 80)]
        pack_into("<4Q", p, 104, free, *totals)
        p[136:] = b"".join(rows)
        changes[portfolio] = bytes(p)
    except ArithmeticError:
        return None
    assert backing(state[portfolio].data, [state[k].data for k in markets]) == backing(
        changes[portfolio], [changes[k] for k in markets])
    return changes, None
