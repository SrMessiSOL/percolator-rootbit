"""Three-phase unbounded integer model of a portfolio refresh."""
from dataclasses import dataclass
from struct import pack_into, unpack_from

from market_model import MAX, valid, word
from position_model import split_legs


def bounded(value):
    if not 0 <= value <= MAX:
        raise ArithmeticError
    return value


@dataclass
class Settlement:
    place: int
    pool: int
    insurance: int
    gains: int
    lent: int
    lock: int
    unpaid: int
    entry: int
    mm: int
    im: int
    released: int
    debt: int

    def collect(self, amount):
        repaid = min(self.lent, amount)
        self.lent -= repaid
        self.insurance = bounded(self.insurance + repaid)
        self.pool = bounded(self.pool + amount - repaid)


def settle(m, row, place):
    side = row[1]
    shift = 0 if side == 1 else 8
    qty, entry, gain, _, _, lock = unpack_from("<6Q", row, 48)
    target = word(m, 304+shift) if side else entry
    contracts, raw = word(m, 320+shift), word(m, 336+shift)
    pos = Settlement(place, *unpack_from("<4Q", m, 360), 0, gain, target, 0, 0, 0, 0)
    # Floor division on signed integers also rounds the magnitude of losses up.
    change = (target - entry) * qty // 10**10
    change = max(-MAX, min(change, MAX - max(pos.gains, gain)))
    lost = max(0, -gain-change)
    pos.unpaid = max(0, gain + change)
    pos.gains = bounded(pos.gains + pos.unpaid - gain)
    pos.collect(min(lock, lost))
    pos.debt = max(0, lost - lock)
    held = max(0, lock - lost)
    exposure = qty if contracts >= raw else -(-contracts * qty // raw)
    premium = -(-exposure // 2_000_000) if contracts < raw else 0
    notional = bounded(-(-exposure * word(m, 280) // 10**6))

    def margin(bps):
        amount = bounded(-(-notional*bps // 10_000) + premium)
        return max(amount, word(m, 256)) if qty else 0

    pos.mm, pos.im = margin(word(m, 216)), margin(word(m, 208))
    pos.lock = min(held, pos.mm)
    cap = bounded(min(MAX, pos.lent + pos.insurance) * int.from_bytes(m[6:8], "little") // 10000)
    money = bounded(pos.pool + min(pos.insurance, max(0, cap - pos.lent)))
    payment = 0
    if not m[4]:
        reserved = max(0, pos.gains - pos.unpaid)
        payment = pos.unpaid if money >= pos.gains else max(0, pos.pool - reserved)
    loan = max(0, payment - pos.pool)
    pos.insurance = bounded(pos.insurance - loan)
    pos.lent += loan
    pos.pool = max(0, pos.pool - payment)
    pos.gains = bounded(pos.gains - payment)
    pos.unpaid = bounded(pos.unpaid - payment)
    pos.released = bounded(held-pos.lock+payment)
    return pos


def refresh(call, state, pid, writable):
    if call.data != bytes([10]) or not 2 <= len(call.keys) <= 10 or len(set(call.keys)) != len(call.keys):
        return None
    dex, pfl, *markets = call.keys
    if not (set(call.keys[1:]) <= writable and valid(state[dex], pid, 80, b"PDEX")
            and valid(state[pfl], pid, 904, b"PFLO") and state[pfl].data[8:40] == bytes(dex)):
        return None
    p = bytearray(state[pfl].data)
    rows = split_legs(p)
    if len(markets) != sum(bool(row[0]) for row in rows):
        return None
    free, previous = word(p, 104), 0
    positions, change = {}, {}
    try:
        for market in markets:
            if not valid(state[market], pid, 472, b"MKTP"):
                return None
            m = state[market].data
            mid = word(m, 8)
            if m[16:48] != bytes(dex) or mid <= previous:
                return None
            previous = mid
            place = next((i for i, r in enumerate(rows) if r[0] and word(r, 8) == mid), None)
            if place is None or rows[place][16:48] != bytes(market):
                return None
            pos = settle(m, rows[place], place)
            positions[market] = pos
            free = bounded(free + pos.released)
        debt = sum(q.debt for q in positions.values())
        if debt >= MAX or debt > free:
            return None
        for q in positions.values():
            q.collect(q.debt)
            free -= q.debt
        for market, q in positions.items():
            amount = min(q.mm - q.lock, free)
            q.lock += amount
            free -= amount
            row = rows[q.place]
            if not (row[1] or word(row, 48) or q.unpaid or q.lock):
                row[:] = bytes(96)
            else:
                pack_into("<5Q", row, 56, q.entry, q.unpaid, q.mm, q.im, q.lock)
            m = bytearray(state[market].data)
            pack_into("<4Q", m, 360, q.pool, q.insurance, q.gains, q.lent)
            change[market] = bytes(m)
        totals = [bounded(sum(word(row, off) for row in rows)) for off in (88, 72, 80)]
        pack_into("<4Q", p, 104, free, *totals)
        p[136:] = b"".join(rows)
        change[pfl] = bytes(p)
    except ArithmeticError:
        return None
    return change, None
