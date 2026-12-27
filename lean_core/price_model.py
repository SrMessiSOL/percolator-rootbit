"""Integer model of a signed price update on a packed Lean market."""
from struct import pack_into, unpack_from

from market_model import MAX, valid, word

CENTER = 2**62
PER_UNIT = 7_200_000_000_000
WINDOW = 720_000


def premium_due(m, now):
    cfg, _, last, premium = unpack_from("<4Q", m, 272)
    since, owed = unpack_from("<2Q", m, 440)
    cap = min(cfg >> 32 & 65535, word(m, 240)) * 10**8
    fade = cfg >> 48
    speed = cap // fade if fade else 0
    elapsed = max(0, min(last + WINDOW, now) - max(last, since))
    first = max(0, abs(premium - CENTER) - max(0, last - since)*speed)
    count = min(elapsed, -(-first // speed)) if speed else elapsed
    # Integrate a progression by averaging the first and last nonzero terms.
    amount = count * (2*first - (count-1)*speed) // 2
    change = amount if premium >= CENTER else -amount
    return ((owed + change) & MAX) - CENTER, cap * WINDOW


def update(call, state, pid, signed, writable, now):
    if len(call.keys) != 2 or len(set(call.keys)) != 2 or len(call.data) != 9:
        return None
    market, signer = call.keys
    if not (market in writable and signer in signed and valid(state[market], pid, 456, b"MKTP")):
        return None
    m = bytearray(state[market].data)
    price = word(call.data, 1)
    old, last = unpack_from("<2Q", m, 280)
    if m[4] or m[48:80] != bytes(signer) or last >= now or not 1 <= price <= 10**12:
        return None
    oi1, oi2, raw1, raw2 = unpack_from("<4Q", m, 320)
    delta = (price - old)*10_000
    if abs(delta) > MAX or max(oi1, oi2) * price > 10**23:
        return None
    unpaid, limit = premium_due(m, now)
    if oi1 or oi2 or raw1 or raw2:
        rate = word(m, 240)
        if now == last+1 and rate > 1:
            rate //= 2
        cap = (old * rate // 10_000)*10_000
        due = abs(unpaid) * old // PER_UNIT
        if not abs(delta) <= cap <= MAX or due > MAX:
            return None
        funding = min(due, cap-abs(delta))
        charged = -(-funding*PER_UNIT // max(old, 1))
        sign = 1 if unpaid >= 0 else -1
        delta -= sign * funding
        rest = sign * min(abs(unpaid)-charged, limit)
    else:
        rest = 0
    if not 0 <= CENTER + rest <= MAX:
        return None
    for shift, units, contracts, step in ((0, raw1, oi1, delta), (8, raw2, oi2, -delta)):
        base = units or 1
        held = (min(contracts, base) if step > 0 else contracts) if units else 1
        residue = min(word(m, 424+shift), base-1)
        change, remainder = divmod(residue + held*step, base)
        index = word(m, 304+shift) + change
        if not 0 <= index <= MAX:
            return None
        pack_into("<Q", m, 304+shift, index)
        pack_into("<Q", m, 424+shift, remainder)
    pack_into("<2Q", m, 280, price, now)
    pack_into("<Q", m, 448, CENTER + rest)
    return {market: bytes(m)}, (4, now, price, 0, 0)
