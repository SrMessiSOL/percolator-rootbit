"""Mathematical account transitions for the pinned Lean market replay.

This model uses unbounded Python integers and whole records. Token handling
models only the initialized classical SPL fixtures in market_cases.py.
"""

from struct import pack, unpack_from

from solders.pubkey import Pubkey

SPL = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
MAX = 2**64 - 1


def word(data, offset):
    return unpack_from("<Q", data, offset)[0]


def updated(data, offset, value):
    return data[:offset] + pack("<Q", value) + data[offset + 8:]


def valid(record, owner, length, marker):
    return (record and record.owner == owner and record.lamports
            and len(record.data) == length and record.data[:4] == marker)


def ceil_bps(n):
    return -(-n // 10000)


def create(call, accounts, pid, signed, writable, now):
    if len(call.data) != 217 or len(call.keys) != 4 or len(set(call.keys)) != 4:
        return None
    dex, market, mint, oracle = call.keys
    if not ({dex, market} <= writable and market in signed
            and valid(accounts[dex], pid, 80, b"PDEX")
            and valid(accounts[market], pid, 472, bytes(4))):
        return None
    book = accounts[dex].data
    serial = word(book, 72)
    im, mm, liq, fee, move, oi, age, minimum, funding, front = unpack_from("<10Q", call.data, 1)
    reward, insurance, provider, refund = unpack_from("<32s32s32s32s", call.data, 81)
    min_buffer = word(call.data, 209)
    step = 5 * move + ceil_bps(12 * move**2)
    if not (book[8:40] == bytes(mint) and 1 <= serial < MAX
            and liq <= mm <= im <= 10000 and 1 <= move <= 1500
            and ceil_bps((10000 + liq) * step) + liq <= mm <= im - move
            and 1 <= age <= 1512000 and 1 <= minimum <= 10**17
            and 1 <= oi <= 10**13 and fee <= 1000 and front <= 10000 and min_buffer <= 10000
            and (not funding or 1 <= (funding >> 32) & 65535 <= 1000)
            and (any(reward) or (not fee and any(insurance))) and any(refund)):
        return None
    neutral = 2**62
    data = (pack("<4sBBHQ", b"MKTP", 0, 0, front, serial)
            + bytes(dex) + bytes(oracle) + reward + insurance + provider + refund
            + pack("<14Q", im, mm, liq, fee, move, oi, minimum, age, funding,
                   0, now, neutral, neutral, neutral)
            + bytes(128) + pack("<3Q", neutral, 0, min_buffer))
    assert len(data) == 472 and not any(data[320:448])
    return {dex: updated(book, 72, serial + 1), market: data}, (2, now, serial, 0, 0)


def distribute(data, pool, insurance, gains, buffer, rewards):
    """Redistribute residual money only after the final claim or empty resolution."""
    before = pool + insurance + buffer + rewards
    if not gains:
        insured, recipient = any(data[112:144]), any(data[80:112])
        loose = buffer if not any(data[144:176]) else 0
        buffer -= loose
        insurance = (insurance + pool + (0 if recipient else loose)) if insured else 0
        pool = 0
        rewards = before - insurance - buffer
    assert pool + insurance + buffer + rewards == before
    return pool, insurance, buffer, rewards


def resolve(call, accounts, pid, writable, now):
    if call.data != b"\x10" or len(call.keys) != 1:
        return None
    key, = call.keys
    if key not in writable or not valid(accounts[key], pid, 472, b"MKTP"):
        return None
    data = accounts[key].data
    if data[4] != 1 or any(data[320:360]) or word(data, 456) >= now:
        return None
    pool, insurance, gains, _, buffer, rewards = unpack_from("<6Q", data, 360)
    num = min(pool, gains)
    pool, insurance, buffer, rewards = distribute(data, pool, insurance, gains, buffer, rewards)
    if max(insurance, rewards) > MAX:
        return None
    amounts = pack("<8Q", pool, insurance, gains, 0, buffer, rewards, num, gains)
    return {key: data[:4] + b"\x02" + data[5:360] + amounts + data[424:]}, (16, now, gains, 0, 0)


def deposit(call, accounts, pid, signed, writable, transfers, logs, index):
    if len(call.keys) != 7 or len(call.data) < 9 or len(set(call.keys)) != 7:
        return None
    dex, goal, payer, source, mint, vault, token = call.keys
    tag, amount = unpack_from("<BQ", call.data)
    length, marker, exchange, offset = {
        6: (904, b"PFLO", 8, 104),
        8: (472, b"MKTP", 16, 368),
        24: (472, b"MKTP", 16, 392),
    }[tag]
    if not (payer in signed and {source, goal, vault} <= writable
            and valid(accounts[dex], pid, 80, b"PDEX")
            and valid(accounts[goal], pid, length, marker) and token == SPL):
        return None
    book, target = accounts[dex].data, accounts[goal].data
    held = word(target, offset)
    if not (target[exchange:exchange + 32] == bytes(dex) and (tag == 6 or target[4] in (0, 1))
            and book[8:72] == bytes(mint) + bytes(vault)
            and accounts[source] and accounts[source].lamports and accounts[vault]
            and accounts[vault].lamports and 0 < amount <= MAX - held):
        return None
    transfers.append((index, SPL, (source, mint, vault, payer), pack("<BQB", 12, amount, book[5])))
    left, right = accounts[source].data, accounts[vault].data
    # The fixture contract narrows the model to one standard token layout.
    assert all(accounts[k].owner == SPL for k in (source, mint, vault))
    assert left[:64] == bytes(mint) + bytes(payer) and right[:32] == bytes(mint)
    assert left[108] == right[108] == 1 and accounts[mint].data[44:46] == bytes([book[5], 1])
    debit, credit = word(left, 64), word(right, 64)
    if debit < amount:
        logs.append("Program log: Error: insufficient funds")
        return None
    assert credit + amount <= MAX
    writes = {goal: updated(target, offset, held + amount),
              source: updated(left, 64, debit - amount), vault: updated(right, 64, credit + amount)}
    assert word(writes[goal], offset) - held == word(writes[vault], 64) - credit == debit - word(writes[source], 64)
    return writes, (tag, amount, 0, 0, 0)


def derive_vault(dex, bump, pid):
    try:
        return Pubkey.create_program_address([b"dvlt", bytes(dex), bytes([bump])], pid)
    except Exception as exc:
        # This solders version does not export the PubkeyError class.
        if type(exc).__name__ != "PubkeyError":
            raise
        return None


def backing_allows(data, tag, remaining):
    """Core Audit.PotPayout.Allowed, using the unbounded Positions definitions."""
    if tag == 9:
        rate = unpack_from("<H", data, 6)[0]
        pool, insurance, owed, lent = unpack_from("<4Q", data, 360)

        def limit(amount):
            return min(amount + lent, MAX) * rate // 10000

        def funds(amount):
            return pool + min(amount, max(0, limit(amount) - lent))

        if limit(insurance) > MAX or funds(insurance) > MAX:
            return False
        return data[4] == 2 or min(owed, funds(insurance)) <= funds(remaining)
    if tag == 25:
        larger = max(unpack_from("<2Q", data, 320))
        worth = -(-(larger * word(data, 280)) // 1_000_000)
        return worth <= MAX and ceil_bps(worth * word(data, 464)) <= remaining
    return tag == 21


def payout(call, accounts, pid, signed, writable, transfers, logs, index, slot):
    """Pay a beneficiary or trader after validating the affected positions."""
    if len(call.keys) < 7 or len(call.data) < 9 or len(set(call.keys[:7])) != 7:
        return None
    dex, ledger, signer, dest, mint, vault, token = call.keys[:7]
    tag, asked = unpack_from("<BQ", call.data)
    if tag != 7 and len(call.keys) != 7:
        return None
    key, offset = {7: (40, 104), 9: (112, 368), 21: (80, 400), 25: (144, 392)}[tag]
    size, marker, exchange = (904, b"PFLO", 8) if tag == 7 else (472, b"MKTP", 16)
    if not (signer in signed and {ledger, dest, vault} <= writable and token == SPL
            and valid(accounts[dex], pid, 80, b"PDEX")
            and valid(accounts[ledger], pid, size, marker)):
        return None
    book, data = accounts[dex].data, accounts[ledger].data
    beneficiary = data[key:key + 32]
    held = word(data, offset)
    amount = held if tag == 21 and asked == 0 else asked
    if not (data[exchange:exchange+32] == bytes(dex) and (tag == 7 or any(beneficiary))
            and beneficiary == bytes(signer)
            and book[8:72] == bytes(mint) + bytes(vault)
            and accounts[dest] and accounts[dest].lamports and accounts[vault]
            and accounts[vault].lamports and 0 < amount <= held
            and derive_vault(dex, book[4], pid) == vault):
        return None
    if tag == 7:
        from position_model import ready
        if not ready(data, call.keys[7:], call.keys[:7], accounts, pid, slot):
            return None
        if not word(data, 128) <= held - amount + word(data, 112) <= MAX:
            return None
    elif not backing_allows(data, tag, held - amount):
        return None
    transfers.append((index, SPL, (vault, mint, dest, vault), pack("<BQB", 12, amount, book[5])))
    left, right = accounts[vault].data, accounts[dest].data
    assert all(accounts[k].owner == SPL for k in (dest, mint, vault))
    assert left[:64] == bytes(mint) + bytes(vault) and right[:32] == bytes(mint)
    assert left[108] == right[108] == 1 and accounts[mint].data[44:46] == bytes([book[5], 1])
    debit, credit = word(left, 64), word(right, 64)
    if debit < amount:
        logs.append("Program log: Error: insufficient funds")
        return None
    assert credit + amount <= MAX
    writes = {ledger: updated(data, offset, held - amount), vault: updated(left, 64, debit - amount),
              dest: updated(right, 64, credit + amount)}
    assert held - word(writes[ledger], offset) == debit - word(writes[vault], 64) == word(writes[dest], 64) - credit
    return writes, (tag, amount, 0, 0, 0)
