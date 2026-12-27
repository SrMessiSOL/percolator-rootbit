"""Whole-account reference transitions, independent of the compiler and ELF."""
from struct import pack_into, unpack_from

from market_model import MAX, distribute, valid, word


def split_legs(portfolio):
    return [portfolio[off:off+96] for off in range(136, 904, 96)]


def close_or_claim(call, state, pid, writable, slot):
    if len(call.keys) != 2 or len(set(call.keys) & writable) != 2:
        return None
    market, portfolio = call.keys
    if not (valid(state[market], pid, 456, b"MKTP") and valid(state[portfolio], pid, 904, b"PFLO")):
        return None
    m, p = (bytearray(state[key].data) for key in call.keys)
    legs = split_legs(p)
    free, locked, maintenance, initial = unpack_from("<4Q", p, 104)
    if call.data == b"\x0d":
        if m[4] not in (0, 1):
            return None
        leg = next((r for r in legs if r[0] and r[8:16] == m[8:16]), None)
        if leg is None or not leg[1] or leg[16:48] != bytes(market):
            return None
        units, entry, gain, mm, im, release = unpack_from("<6Q", leg, 48)
        shift = 0 if leg[1] == 1 else 8
        if word(m, 304+shift) != entry:
            return None
        oi, basis = word(m, 320+shift), word(m, 336+shift)
        remove = units if basis <= oi else units * oi // basis
        if m[4] == 0 and remove != 0:
            return None
        totals = free + release, locked - release, maintenance - mm, initial - im
        side = oi - remove, basis - units, word(m, 352) - 1
        if not all(0 <= x <= MAX for x in (*totals, *side)):
            return None
        for off, value in zip((320+shift, 336+shift, 352), side, strict=True):
            pack_into("<Q", m, off, value)
        pack_into("<4Q", p, 104, *totals)
        if gain:
            leg[1] = 0
            leg[48:56] = bytes(8)
            leg[72:] = bytes(24)
        else:
            leg[:] = bytes(96)
        assert free + locked == sum(totals[:2])
        event = (13, slot, units, 0, 0)
    else:
        if len(call.data) != 2 or call.data[1] >= 8 or m[4] != 2 or p[8:40] != m[16:48]:
            return None
        leg = legs[call.data[1]]
        if not (leg[0] and leg[16:48] == bytes(market) and not leg[1]
                and word(leg, 48) == word(leg, 88) == 0):
            return None
        gain = word(leg, 64)
        pool, insurance, gains, front, buffer, rewards, num, den = unpack_from("<8Q", m, 360)
        payment = gain * num // den if den else 0
        if not (payment <= pool and gain <= gains and free + payment <= MAX):
            return None
        balances = distribute(m, pool-payment, insurance, gains-gain, buffer, rewards)
        if max(balances) > MAX:
            return None
        assert free + pool + insurance + buffer + rewards == free + payment + sum(balances)
        pack_into("<6Q", m, 360, balances[0], balances[1], gains-gain, front, *balances[2:])
        pack_into("<Q", p, 104, free+payment)
        leg[:] = bytes(96)
        event = (17, slot, gain, 0, 0)
    p[136:] = b"".join(legs)
    return {market: bytes(m), portfolio: bytes(p)}, event


def ready(data, trailing, fixed, state, pid, slot):
    """Search only up to the first matching key, in the supplied order."""
    for leg in split_legs(data):
        if not (leg[0] and leg[1]):
            continue
        seen = set(fixed)
        for key in trailing:
            if key in seen:
                return False
            seen.add(key)
            if bytes(key) == leg[16:48]:
                break
        else:
            return False
        if not valid(state[key], pid, 456, b"MKTP"):
            return False
        market = state[key].data
        shift = 0 if leg[1] == 1 else 8
        raw, entry, _, cache_mm, cache_im, locked = unpack_from("<6Q", leg, 48)
        price, last = unpack_from("<QQ", market, 280)
        if entry != word(market, 304+shift):
            return False
        if market[4] == 0 and (not price or slot > last + word(market, 264)):
            return False
        oi, basis = word(market, 320+shift), word(market, 336+shift)
        units = min(raw, -(-raw * oi // basis)) if basis else 0
        value = -(-units * price // 1_000_000)
        if value > MAX:
            return False
        floor = word(market, 256) if raw else 0
        extra = -(-units // 2_000_000) if basis > oi else 0
        mm, im = (max(floor, -(-value * word(market, at) // 10_000) + extra)
                  for at in (216, 208))
        if (cache_mm, cache_im) != (mm, im) or locked < mm:
            return False
    return True
