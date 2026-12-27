"""Independent signed-position model of direct trade with settled, uncut legs."""

from struct import pack, pack_into, unpack

from market_model import MAX, valid, word

SCALE = 10**6
ZERO = 2**62


def premium_update(book, slot, quantity, price, interest):
    """Accumulate each premium slot explicitly, independent of the closed form."""
    mark, last = word(book, 280), word(book, 288)
    start = word(book, 440)
    cfg = word(book, 272)
    cap = min((cfg >> 32) & 65535, word(book, 240)) * 10**8
    fade = cfg >> 48
    speed = cap // fade if fade else 0
    old = word(book, 296) - ZERO
    if abs(old) > 10**12:
        return False

    def premium(t):
        size = max(0, abs(old) - speed * max(0, t-start))
        return -size if old < 0 else size

    owed = ZERO
    if word(book, 320) or word(book, 328):
        owed = word(book, 448) + sum(premium(t) for t in range(max(start, last), min(slot, last+720000)))
    if not 0 <= owed <= MAX:
        return False
    target = min(abs(price-mark)*SCALE//mark, cap//SCALE) * SCALE
    if price < mark:
        target = -target
    previous = premium(slot)
    weight = min(quantity*SCALE//interest, 250000)
    step = abs(target-previous) * weight // SCALE
    moved = previous + (step if target >= previous else -step)
    pack_into("<Q", book, 296, ZERO+moved)
    pack_into("<2Q", book, 440, slot, owed)
    return True


def trade(call, state, pid, signed, writable, slot):
    if len(call.keys) in (5, 7):
        from paired_model import paired_trade
        return paired_trade(call, state, pid, signed, writable, slot)
    if len(call.keys) != 6 or len(set(call.keys)) != 6 or len(call.data) < 19:
        return None
    tag, reduce_a, reduce_b, size, given = unpack("<BBBQQ", call.data[:19])
    dex, bid, ask, buyer, seller, market = call.keys
    if tag != 11 or not {buyer, seller} <= signed or not {bid, ask, market} <= writable:
        return None
    if not valid(state[dex], pid, 80, b"PDEX") or not valid(state[market], pid, 456, b"MKTP"):
        return None
    m = bytearray(state[market].data)
    number, mark = word(m, 8), word(m, 280)
    im, mm, minimum = word(m, 208), word(m, 216), word(m, 256)
    fee, oi = word(m, 232), (word(m, 320), word(m, 328))
    if m[16:48] != bytes(dex) or number == 0 or not mm <= im <= 10000 or fee > 10000:
        return None
    if oi != (word(m, 336), word(m, 344)) or mark > 10**12:
        return None
    pool, insurance, fronted = (word(m, off) for off in (360, 368, 384))
    limit = min(MAX, insurance + fronted) * int.from_bytes(m[6:8], "little") // 10000
    if limit > MAX or pool + min(insurance, max(0, limit-fronted)) > MAX:
        return None

    # The sign encodes the side. Positive is long, negative is short.
    holdings = []
    for key, authority in ((bid, buyer), (ask, seller)):
        if not valid(state[key], pid, 904, b"PFLO"):
            return None
        portfolio = bytearray(state[key].data)
        if portfolio[8:72] != bytes(dex) + bytes(authority):
            return None
        row = None
        for at in range(136, 904, 96):
            if not portfolio[at]:
                if any(portfolio[at+72:at+96]):
                    return None
                continue
            if row is not None or portfolio[at+8:at+48] != pack("<Q32s", number, bytes(market)):
                return None
            side = portfolio[at+1]
            units = word(portfolio, at+48)
            if side not in (1, 2) or word(portfolio, at+64) or units > oi[side-1]:
                return None
            if units and word(portfolio, at+56) != word(m, 296+side*8):
                return None
            row = at, units if side == 1 else -units, word(portfolio, at+88)
        holdings.append((key, portfolio, *(row or (136, 0, 0))))
    x, y = (h[3] for h in holdings)
    a, b = x + size, y - size
    add_a, add_b = max(0, size+min(0, x)), max(0, size-max(0, y))
    if size and (not mark or m[4] > 1 or given > 10**12 or reduce_a and add_a or reduce_b and add_b):
        return None
    price = given or mark
    outside = abs(price-mark)*10000 > mark*(im-mm)
    if outside and (add_a or add_b) or m[4] and add_a and add_b:
        return None
    diff = (abs(price-mark)*size + SCALE-1)//SCALE
    if price < mark:
        diff = -diff

    def share(qty, rate):
        value = (qty*mark+SCALE-1)//SCALE
        return (value*rate+9999)//10000

    fees = share(add_a, fee), share(add_b, fee)
    rewards = word(m, 400) + sum(fees)
    if rewards > MAX:
        return None
    if size:
        old_net = abs(x) + abs(y)
        change = (abs(a) + abs(b) - old_net)//2
        longs, shorts = (q + change for q in oi)
        total = max(longs, shorts)
        active = word(m, 352) - bool(x) - bool(y)
        if active < 0 or total > 10**16 or min(longs, shorts) < 0:
            return None
        active += bool(a) + bool(b)
        if active > MAX or total * mark > MAX*SCALE:
            return None
        if add_a and add_b and (total > min(word(m, 248), 10**13) or total*mark > 10**17*SCALE):
            return None
        moved = max(add_a, add_b)
        if moved and fee and not premium_update(m, slot, moved, price, total):
            return None
        pack_into("<5Q", m, 320, longs, shorts, longs, shorts, active)
        pack_into("<Q", m, 400, rewards)

    result = {market: bytes(m)}
    for (key, p, at, _, held), units, get, new, charge in zip(
            holdings, (a, b), (-diff, diff), (add_a, add_b), fees, strict=True):
        capital = word(p, 104)
        upkeep, initial = (max(minimum, share(abs(units), rate)) if units else 0 for rate in (mm, im))
        if max(initial, upkeep) > MAX:
            return None
        if size:
            # Free only the excess of this lock before paying the counterparty.
            available = capital + max(0, held-upkeep) + max(0, get)
            due = charge + max(0, -get)
            money = capital + held + get - charge
            if not due <= available <= MAX or money > MAX:
                return None
            locked = min(money, upkeep)
            need = new or (outside and get < charge)
            if need or get < charge:
                if not m[4] and slot > word(m, 288) + word(m, 264):
                    return None
                if locked < upkeep or need and money < initial:
                    return None
            capital = money - locked
            if units:
                side = 1 if units > 0 else 2
                p[at:at+96] = pack("<BB6xQ32s6Q", 1, side, number, bytes(market), abs(units),
                                   word(m, 296+side*8), 0, upkeep, initial, locked)
            else:
                p[at:at+96] = bytes(96)
        else:
            if (word(p, at+72), word(p, at+80)) != (upkeep, initial):
                return None
            if held > upkeep or capital and held != upkeep or capital + held > MAX:
                return None
            locked = held
        pack_into("<4Q", p, 104, capital, locked, upkeep, initial)
        result[key] = bytes(p)

    def money(data):
        return word(data, 104) + sum(word(data, at+88) for at in range(136, 904, 96))

    assert sum(money(state[k].data) for k in (bid, ask)) == sum(
        money(result[k]) for k in (bid, ask)) + sum(fees)
    return result, None
