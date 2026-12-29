"""Independent account model for Lean Core takeovers, with unbounded arithmetic."""
from dataclasses import dataclass
from struct import pack, pack_into, unpack_from

from market_model import MAX, valid, word


def ceil_div(a, b):
    return -(-a // b)


def piece(held, ask, mark, mm_rate, fee_rate, minimum, shortage, cut):
    """Return size or zero. Convert lower bounds to contracts independently."""
    allowance = 6 + 2 * (mark // 10**6) * cut
    if shortage + allowance > MAX:
        return 0

    def threshold(money, rate):
        if rate <= 0:
            return MAX
        nominal = min(MAX, ceil_div(money * 10000, rate))
        return min(MAX, ceil_div(nominal * 10**6, mark))

    net = mm_rate - fee_rate
    lower = max(1, threshold(minimum, mm_rate), threshold(allowance, net))
    need = max(lower, threshold(allowance + shortage, net))
    if held <= need + lower:
        need = held
    if ask < need and (ask < lower or held < ask + 2 * lower):
        return 0
    return min(ask, need)


def margins(book, side, size):
    if not size:
        return 0, 0
    oi, basis = word(book, 312 + side * 8), word(book, 328 + side * 8)
    cut = basis > oi
    positions = ceil_div(size * oi, basis) if cut else size
    notional = ceil_div(positions * word(book, 280), 10**6)
    extra = ceil_div(positions, 2_000_000) if cut else 0
    if notional > MAX:
        return MAX + 1, MAX + 1
    return tuple(max(word(book, 256), ceil_div(notional * word(book, off), 10000) + extra)
                 for off in (216, 208))


@dataclass(frozen=True)
class Holding:
    offset: int
    side: int
    qty: int
    gain: int
    locked: int


def takeover(call, state, pid, signed, writable, slot):
    if not 5 <= len(call.keys) <= 20 or len(call.keys) != len(set(call.keys)):
        return None
    dex, loser, taker, owner, *markets = call.keys
    if len(call.data) != 1 + 8 * len(markets) or call.data[0] != 15:
        return None
    orders = [(key, word(call.data, i * 8 + 1)) for i, key in enumerate(markets)
              if word(call.data, i * 8 + 1)]
    if len(orders) != 1 or owner not in signed or not {loser, taker, *markets} <= writable:
        return None
    (selected, requested), = orders
    if not valid(state[dex], pid, 80, b"PDEX"):
        return None
    ids, books, available, young = {}, {}, {}, {}
    for key in markets:
        if not valid(state[key], pid, 456, b"MKTP"):
            return None
        book = state[key].data
        if book[16:48] != bytes(dex) or word(book, 8) <= max(ids.keys(), default=0):
            return None
        ids[word(book, 8)] = key
        books[key] = book
        pool, insurance, _, lent = unpack_from("<4Q", book, 360)
        limit = min(MAX, insurance + lent) * unpack_from("<H", book, 6)[0] // 10000
        available[key] = pool + min(insurance, max(0, limit - lent))
        if max(limit, available[key]) > MAX:
            return None
        young[key] = bool(word(book, 280) and slot <= word(book, 288) + word(book, 264))
    current = bytearray(books[selected])
    if current[4] or not young[selected]:
        return None

    x, y = {}, {}
    portfolios = {}
    credit = gains = 0
    for participant, places in ((taker, y), (loser, x)):
        if not valid(state[participant], pid, 904, b"PFLO"):
            return None
        record = state[participant].data
        if record[8:40] != bytes(dex) or participant == taker and record[40:72] != bytes(owner):
            return None
        portfolios[participant] = bytearray(record)
        for at in range(136, 904, 96):
            if not record[at]:
                continue
            market = ids.get(word(record, at + 8))
            if market is None or market in places or record[at + 16:at + 48] != bytes(market):
                return None
            book = books[market]
            side = record[at + 1]
            size, index, gain, mm, im, locked = unpack_from("<6Q", record, at + 48)
            if size and (side not in (1, 2) or size > word(book, 328 + 8 * side)
                         or index != word(book, 296 + 8 * side)):
                return None
            if (mm, im) != margins(book, side, size) or locked > mm or (locked < mm and word(record, 104)):
                return None
            places[market] = Holding(at, side, size, gain, locked)
            if not book[4]:
                owed = word(book, 376)
                funds = available[market]
                payable = gain if funds >= owed else max(0, word(book, 360) - max(0, owed - gain))
                if payable:
                    return None
                if participant == taker:
                    if size and not young[market]:
                        return None
                    if owed:
                        credit += gain * min(owed, funds) // owed
                elif young[market]:
                    gains += gain

    if selected not in x:
        return None
    a = x[selected]
    vacant = next((off for off in range(136, 904, 96) if not portfolios[taker][off]), None)
    b = y.get(selected, Holding(vacant, a.side, 0, 0, 0))
    if b.offset is None or (b.qty and b.side != a.side) or a.gain + b.gain > MAX:
        return None
    if selected not in y and any(portfolios[taker][b.offset + 64:b.offset + 96]):
        return None
    upkeep, _ = margins(current, a.side, a.qty)
    short = upkeep - a.locked
    p, q = portfolios[loser], portfolios[taker]
    if short <= 0 or (word(p, 112) + gains >= word(p, 120) and a.locked + a.gain >= 3 * upkeep // 5):
        return None
    oi, basis = word(current, 312 + 8 * a.side), word(current, 328 + 8 * a.side)
    mark = word(current, 280)
    mm_rate, fee_rate = unpack_from("<QQ", current, 216)
    held = a.qty if basis <= oi else a.qty * oi // basis
    qty = piece(held, requested, mark, mm_rate, fee_rate, word(current, 256), short, basis > oi)
    if not qty or not oi:
        return None
    removed = a.qty if qty == held else ceil_div(qty * basis, oi)
    granted = qty * basis // oi
    value = qty * mark // 10**6
    charge = value * fee_rate // 10000
    if max(value, charge, ceil_div(max(unpack_from("<QQ", current, 320)) * mark, 10**6)) > MAX:
        return None
    fee = min(charge, a.locked * removed // a.qty)
    after_basis = basis + granted - removed
    n = word(current, 352)
    after_n = n - (removed == a.qty) + (b.qty == 0)
    if after_basis > 10**16 or n < 1 + bool(b.qty) or after_n > MAX:
        return None
    pack_into("<Q", current, 328 + 8 * a.side, after_basis)
    pack_into("<Q", current, 352, after_n)
    index = word(current, 296 + 8 * a.side)
    for data, old, size, delta in ((p, a, a.qty - removed, -fee), (q, b, b.qty + granted, fee)):
        funds = old.locked + word(data, 104) + delta
        mm, im = margins(current, a.side, size)
        if min(funds, size) < 0 or max(funds, mm, im, size) > MAX:
            return None
        lock = min(mm, funds)
        before = margins(books[selected], old.side, old.qty)
        header = unpack_from("<3Q", data, 112)
        other = tuple(n - used for n, used in zip(header, (old.locked, *before), strict=True))
        carried = tuple(n + added for n, added in zip(other, (lock, mm, im), strict=True))
        if min(other) < 0 or max(carried) > MAX:
            return None
        if data is q:
            capital = funds - lock + carried[0]
            if capital > MAX or carried[0] != carried[1] or capital + credit < carried[2]:
                return None
        row = bytes(96)
        if size or old.gain:
            row = pack("<BB6xQ32s6Q", 1, a.side if size else 0, word(current, 8), bytes(selected),
                       size, index if size else 0, old.gain, mm, im, lock)
        data[old.offset:old.offset + 96] = row
        totals = [sum(word(data, off) for off in range(start, 904, 96)) for start in (224, 208, 216)]
        if max(totals) > MAX:
            return None
        pack_into("<4Q", data, 104, funds - lock, *totals)

    def capital(data):
        return word(data, 104) + sum(word(data, off) for off in range(224, 904, 96) if data[off - 88])

    assert capital(p) + capital(q) == capital(state[loser].data) + capital(state[taker].data)
    return {selected: bytes(current), loser: bytes(p), taker: bytes(q)}, None
