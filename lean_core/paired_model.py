"""Independent aggregate model for the zero- and two-market trade profiles."""

from struct import pack, pack_into, unpack_from

from market_model import MAX, valid, word


def paired_trade(call, state, pid, signed, writable, slot):
    dex, bid, ask, buyer, seller, *books = call.keys
    if len(books) not in (0, 2) or len(call.data) < 1 + 18*len(books):
        return None
    if len(set(call.keys)) != len(call.keys) or not {buyer, seller} <= signed:
        return None
    if not {bid, ask, *books} <= writable or not valid(state[dex], pid, 80, b"PDEX"):
        return None
    sides = {}
    for key, owner in ((bid, buyer), (ask, seller)):
        if not valid(state[key], pid, 904, b"PFLO"):
            return None
        row = bytearray(state[key].data)
        if row[8:72] != bytes(dex) + bytes(owner):
            return None
        if (books and any(row[328:])) or (not books and any(row[136::96])):
            return None
        sides[key] = row

    def sums(row):
        return tuple(sum(word(row, base+field) for base in range(136, 904, 96))
                     for field in (88, 72, 80))

    money = {k: word(p, 104) + sums(p)[0] for k, p in sides.items()}
    changes = {}
    needs_initial = False
    stale = False
    previous = 0
    for i, key in enumerate(books):
        if not valid(state[key], pid, 472, b"MKTP"):
            return None
        market = bytearray(state[key].data)
        mid, mark = word(market, 8), word(market, 280)
        if market[16:48] != bytes(dex) or mid <= previous or market[4] or word(market, 232) or any(market[6:8]):
            return None
        previous = mid
        im, mm, minimum = word(market, 208), word(market, 216), word(market, 256)
        if not (mm <= im <= 10000 and minimum <= 10**14 and 0 < mark <= 10**10):
            return None

        def margins(amount):
            value = -(-abs(amount) * mark // 10**6)
            return tuple(max(minimum, -(-value * bps // 10000)) if amount else 0 for bps in (mm, im))

        def record(amount):
            if not amount:
                return bytes(96)
            side = 1 if amount > 0 else 2
            maintenance, initial = margins(amount)
            return pack("<BB6xQ32s6Q", 1, side, mid, bytes(key), abs(amount), word(market, 296+8*side),
                        0, maintenance, initial, maintenance)

        a, b, qty, price = unpack_from("<BBQQ", call.data, 1 + i*18)
        offset = 136 + i*96
        old = word(market, 320)
        if old > 10**9 or unpack_from("<5Q", market, 320) != (old, old, old, old, 2*bool(old)):
            return None
        x = old if state[bid].data[offset+1] == 1 else -old
        if any(sides[k][offset:offset+96] != record(n) for k, n in ((bid, x), (ask, -x))):
            return None
        if i and not old and qty and not state[bid].data[136] and not word(call.data, 3):
            return None
        if qty and (price not in (0, mark) or (a or b) and qty > -x):
            return None
        y = x + qty
        if abs(y) > 10**9:
            return None
        if qty and y > 0:
            if y > word(market, 248):
                return None
            needs_initial = True
        if (qty or x) and slot > word(market, 288) + word(market, 264):
            stale = True
        sides[bid][offset:offset+96] = record(y)
        sides[ask][offset:offset+96] = record(-y)
        pack_into("<5Q", market, 320, *([abs(y)] * 4), 2*bool(y))
        changes[key] = bytes(market)
    for key, row in sides.items():
        held, maintenance, initial = sums(row)
        if max(held, maintenance, initial, money[key]) > MAX or held > money[key]:
            return None
        if needs_initial and (stale or money[key] < initial):
            return None
        pack_into("<4Q", row, 104, money[key]-held, held, maintenance, initial)
        assert money[key] == word(row, 104) + sums(row)[0]
        changes[key] = bytes(row)
    return changes, None
