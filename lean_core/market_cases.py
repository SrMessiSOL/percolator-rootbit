"""Signed scenarios for the 521fd3c market and classical SPL wire contracts."""

from dataclasses import replace
from struct import pack

from solders.account import Account
from solders.pubkey import Pubkey

from oracle import Call
from market_model import derive_vault

TOKEN = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
U64 = 2**64 - 1


def market_cases(dex, portfolio, owner, other, market, pid, balance, slot, *, no_markets=False):
    mint = Pubkey.new_unique()
    source = Pubkey.new_unique()
    vault, bump = Pubkey.find_program_address([b"dvlt", bytes(dex)], pid)
    keys = (dex, market, mint, other)
    create = Call(b"", keys, (market,), (dex, market))
    down = Call(bytes([14]), (market,), (), (market,))
    resolve = replace(down, data=bytes([16]))

    def account(data, program=pid):
        return Account(balance, bytes(data), program)

    def token(authority, amount):
        return account(bytes(mint) + bytes(authority) + pack("<Q", amount)
                       + bytes(36) + b"\x01" + bytes(56), TOKEN)

    def initialized(serial=12):
        return {
            dex: account(b"PDEX" + bytes([bump, 6, 0, 0]) + bytes(mint) + bytes(vault) + pack("<Q", serial)),
            owner: account(b"", Pubkey.default()),
            other: account(b"", Pubkey.default()),
            market: account(bytes(4) + b"\x9f" * 468),
            portfolio: account(b"PFLO" + bytes(4) + bytes(dex) + bytes(owner) + bytes(832)),
            mint: account(bytes(44) + bytes([6, 1]) + bytes(36), TOKEN),
            source: token(owner, 200),
            vault: token(vault, 50),
        }

    if no_markets:
        payout = Call(pack("<BQ", 7, 10), (dex, portfolio, owner, source, mint, vault, TOKEN),
                      (owner,), (portfolio, source, vault))
        yield from collateral_cases(payout, other, initialized, account)
        return

    def terms(im=1000, mm=600, liq=40, trade=7, move=100, oi=500, age=100, minimum=1,
              funding=0, front=0, reward=owner, insurance=owner, provider=other, rent=owner, min_buffer=0):
        data = pack("<B10Q", 2, im, mm, liq, trade, move, oi, age, minimum, funding, front)
        data += b"".join(map(bytes, (reward, insurance, provider, rent)))
        return replace(create, data=data + pack("<Q", min_buffer))

    zero = Pubkey.default()
    yield "create dirty market", [terms()], None, initialized()
    yield "maximum buffer share", [terms(min_buffer=10000)], None, initialized()
    yield "excess buffer share", [terms(min_buffer=10001)], 0, initialized()
    yield "legacy terms without share", [replace(terms(), data=terms().data[:209])], 0, initialized()
    yield "last serial and maximal terms", [terms(im=10000, mm=8700, move=1200, liq=0,
        trade=1000, oi=10**13, age=1512000, minimum=10**17, funding=(1000 << 32) + (1 << 62),
        front=10000)], None, initialized(U64 - 1)
    yield "zero fee without recipient", [terms(trade=0, reward=zero)], None, initialized()
    yield "last recipient byte", [terms(reward=bytes(31) + b"\x01")], None, initialized()
    yield "exact five step boundary", [terms(mm=512, im=612, liq=0)], None, initialized()
    yield "no serial", [terms()], 0, initialized(0)
    yield "serial overflow", [terms()], 0, initialized(U64)
    yield "reuse market", [terms(), terms()], 1, initialized()
    yield "fresh market rollback", [terms(), down], 1, initialized()
    for label, kwargs in (
        ("initial margin cap", dict(im=10001)), ("maintenance", dict(mm=1001)),
        ("liquidation", dict(liq=601)), ("move minimum", dict(move=0)),
        ("move maximum", dict(move=1501)), ("five steps", dict(mm=511, liq=0)),
        ("maintenance gap", dict(im=699)), ("zero age", dict(age=0)),
        ("age maximum", dict(age=1512001)), ("zero minimum", dict(minimum=0)),
        ("minimum maximum", dict(minimum=10**17 + 1)), ("OI zero", dict(oi=0)),
        ("OI maximum", dict(oi=10**13 + 1)), ("fee", dict(trade=1001)),
        ("front", dict(front=10001)), ("funding zero field", dict(funding=1)),
        ("funding over cap", dict(funding=1001 << 32)), ("reward", dict(reward=zero)),
        ("no beneficiary", dict(reward=zero, trade=0, insurance=zero)), ("rent", dict(rent=zero)),
    ):
        yield "bad market " + label, [terms(**kwargs)], 0, initialized()
    for label, call in (
        ("unsigned", replace(terms(), signed=())),
        ("read-only dex", replace(terms(), writable=(market,))),
        ("read-only market", replace(terms(), writable=(dex,))),
        ("wrong mint", replace(terms(), keys=(dex, market, owner, other))),
        ("short terms", replace(terms(), data=terms().data[:-1])),
        ("long terms", replace(terms(), data=terms().data + b"x")),
    ):
        yield "create " + label, [call], 0, initialized()

    for index, alias in enumerate((dex, market, mint)):
        call = replace(terms(), keys=(dex, market, mint, alias))
        yield f"create oracle alias {index}", [call], 0, initialized()

    def live(status=1, gains=0, pool=13, insurance=17, buffer=19, rewards=23,
             mask=7, occupied=None, since=0):
        state = initialized()
        data = bytearray(b"MKTP" + bytes([status]) + b"\xa5" * 467)
        data[6:8] = bytes(2)
        data[16:48] = bytes(dex)
        for bit, pos in enumerate((80, 112, 144)):
            data[pos:pos + 32] = bytes(31) + bytes([(mask >> bit) & 1])
        data[264:272] = pack("<Q", 30)
        data[288:296] = pack("<Q", slot - 31)
        data[320:408] = pack("<11Q", 0, 0, 0, 0, 0, pool, insurance, gains, 11, buffer, rewards)
        data[456:472] = pack("<2Q", since, 0)
        if occupied is not None:
            data[occupied + 7] = 1
        state[market] = account(data)
        return state

    yield "wind down then resolve", [down, resolve], 1, live(status=0)
    yield "first eligible resolution slot", [resolve], None, live(since=slot - 1)
    yield "wind down started this slot", [resolve], 0, live(since=slot)
    yield "future wind down slot", [resolve], 0, live(since=slot + 1)
    yield "resolve twice", [resolve, resolve], 1, live()
    for mask in range(8):
        yield f"distribute mask {mask}", [resolve], None, live(mask=mask)
    for gains in (1, 13, 14, U64):
        yield f"freeze ratio {gains}", [resolve], None, live(gains=gains, mask=0)
    for offset in range(320, 360, 8):
        yield f"occupied {offset}", [resolve], 0, live(occupied=offset)
    for status in (0, 2):
        yield f"resolve status {status}", [resolve], 0, live(status=status)
    yield "insurance overflow", [resolve], 0, live(insurance=U64)
    yield "reward overflow", [resolve], 0, live(rewards=U64, mask=1)
    yield "read only resolve", [replace(resolve, writable=())], 0, live()

    def pay(tag, amount=20):
        goal = portfolio if tag == 6 else market
        return Call(pack("<BQ", tag, amount), (dex, goal, owner, source, mint, vault, TOKEN),
                    (owner,), (goal, source, vault))

    for tag in (6, 8, 24):
        call = pay(tag)
        yield f"deposit {tag}", [call], None, live()
        yield f"all funds {tag}", [pay(tag, 200)], None, live(status=0)
        yield f"insufficient tokens {tag}", [pay(tag, 201)], 0, live()
        yield f"unsigned {tag}", [replace(call, signed=())], 0, live()
        yield f"zero amount {tag}", [pay(tag, 0)], 0, live()
        yield f"foreign DEX {tag}", [replace(call, keys=(other,) + call.keys[1:])], 0, live()
        for idx in (4, 5):
            wrong = call.keys[:idx] + (other,) + call.keys[idx + 1:]
            yield f"deposit {tag} wrong role {idx}", [replace(call, keys=wrong,
                writable=call.writable + (other,))], 0, live()
        if tag != 6:
            yield f"resolved deposit {tag}", [call], 0, live(status=2)
            yield f"overflow {tag}", [call], 0, live(**{"insurance" if tag == 8 else "buffer": U64})
        yield f"short deposit {tag}", [replace(call, data=call.data[:-1])], 0, live()
        for extra in (b"x", bytes(range(64))):
            yield f"deposit suffix {tag} {len(extra)}", [replace(call, data=call.data + extra)], None, live()
        for missing in (0, 3, 5):
            state = live()
            del state[call.keys[missing]]
            yield f"absent deposit {tag} role {missing}", [call], 0, state
        wrong_program = replace(call, keys=call.keys[:-1] + (other,))
        yield f"foreign token program {tag}", [wrong_program], 0, live()
        wrong_dex = live()
        key = call.keys[1]
        off = 8 if tag == 6 else 16
        data = wrong_dex[key].data
        wrong_dex[key] = account(data[:off] + bytes(other) + data[off+32:])
        yield f"mismatched DEX {tag}", [call], 0, wrong_dex
        readonly = replace(call, writable=(source, vault))
        yield f"readonly goal {tag}", [readonly], 0, live()
        yield f"repeated deposit {tag}", [call, call, pay(tag, 160)], None, live()
        for prior in (U64 - 20, U64 - 19):
            state = live()
            offset = {6: 104, 8: 368, 24: 392}[tag]
            data = state[key].data
            state[key] = account(data[:offset] + pack("<Q", prior) + data[offset+8:])
            yield f"ledger limit {tag} {prior}", [call], None if prior == U64 - 20 else 0, state
    yield "create and fund", [terms(), pay(8), pay(24)], None, initialized()
    yield "fund portfolios and resolve", [pay(6), pay(8), pay(24), resolve], None, live()
    yield "token rollback after creation", [terms(), pay(8), pay(24, 181)], 2, initialized()
    yield "deposit rollback after resolve", [pay(8), resolve, pay(24)], 2, live()

    def payout_state(tag, held=27, beneficiary=owner, tokens=50, status=0):
        key, field = {9: (112, "insurance"), 21: (80, "rewards"), 25: (144, "buffer")}[tag]
        state = live(status=status, **{field: held})
        data = bytearray(state[market].data)
        # Give the other pots real, different beneficiaries.
        data[80:176] = bytes(other) * 3
        data[key:key+32] = bytes(beneficiary)
        state[market] = account(data)
        state[vault] = token(vault, tokens)
        return state

    def withdrawal(tag, amount=10, signer=owner):
        return Call(pack("<BQ", tag, amount), (dex, market, signer, source, mint, vault, TOKEN),
                    (signer,), (market, source, vault))

    def insured(*, status=0, held=27, rate=5000, cash=2, owed=9, lent=3):
        state = payout_state(9, held=held, status=status)
        data = bytearray(state[market].data)
        data[6:8] = pack("<H", rate)
        data[360:392] = pack("<4Q", cash, held, owed, lent)
        state[market] = account(data)
        return state

    # At 50% the market can pay 2 + (27 + 3) // 2 - 3 = 14.
    # Taking 10 leaves exactly 9, taking 11 leaves only 8.
    yield "insurance exact backing", [withdrawal(9, 10)], None, insured()
    yield "insurance backing short", [withdrawal(9, 11)], 0, insured()
    yield "resolved insurance release", [withdrawal(9, 27)], None, insured(status=2)
    yield "wind down keeps insurance", [withdrawal(9, 27)], 0, insured(status=1)
    yield "underfunded insurance cannot fall", [withdrawal(9, 1)], 0, insured(owed=15)
    yield "saturated insurance basis", [withdrawal(9)], None, insured(held=U64, lent=U64, rate=10000)
    yield "unrepresentable payout funds", [withdrawal(9, 1)], 0, insured(held=1, rate=10000, cash=U64, lent=0)

    def buffered(longs, shorts, mark=1_000_001, rate=4000):
        state = payout_state(25)
        data = bytearray(state[market].data)
        data[280:288] = pack("<Q", mark)
        data[320:336] = pack("<2Q", longs, shorts)
        data[464:472] = pack("<Q", rate)
        state[market] = account(data)
        return state

    # ceil(2 * 1.000001) = 3, then ceil(3 * 40%) = 2, not 1.
    for side, books in (("long", (2, 1)), ("short", (1, 2))):
        yield f"buffer exact backing {side}", [withdrawal(25, 25)], None, buffered(*books)
        yield f"buffer backing short {side}", [withdrawal(25, 26)], 0, buffered(*books)
    yield "buffer released at zero positions", [withdrawal(25, 27)], None, buffered(0, 0, rate=10000)
    yield "unrepresentable open worth", [withdrawal(25)], 0, buffered(U64, 0, rate=0)
    yield "backing failure reverses CPI", [withdrawal(25, 25), withdrawal(25, 1)], 1, buffered(2, 1)

    for tag in (9, 21, 25):
        call = withdrawal(tag)
        state = payout_state(tag)
        yield f"payout {tag}", [call], None, state
        yield f"payout {tag} full", [withdrawal(tag, 27)], None, payout_state(tag, status=2)
        yield f"payout {tag} zero", [withdrawal(tag, 0)], None if tag == 21 else 0, state
        yield f"payout {tag} zero on empty", [withdrawal(tag, 0)], 0, payout_state(tag, held=0)
        yield f"payout {tag} third-party destination", [withdrawal(tag, signer=other)], None, (
            payout_state(tag, beneficiary=other, status=1))
        yield f"payout {tag} ledger limit", [call], None, payout_state(tag, held=U64)
        biggest = payout_state(tag, held=U64, tokens=U64)
        biggest[source] = token(owner, 0)
        yield f"payout {tag} maximum transfer", [withdrawal(tag, U64)], None, biggest
        yield f"payout {tag} repeated", [call, call, withdrawal(tag, 7)], None, state
        yield f"payout {tag} after depletion", [call, call, call], 2, state
        yield f"payout {tag} failed CPI", [call], 0, payout_state(tag, tokens=9)
        yield f"payout {tag} second CPI fails", [call, call], 1, payout_state(tag, tokens=19)
        yield f"payout {tag} wrong signer", [withdrawal(tag, signer=other)], 0, state
        yield f"payout {tag} no beneficiary", [call], 0, payout_state(tag, beneficiary=zero)
        corrupted = bytes(owner)[:31] + bytes([bytes(owner)[31] ^ 1])
        yield f"payout {tag} beneficiary last byte", [call], 0, payout_state(tag, beneficiary=corrupted)
        for extra in (b"x", bytes(range(64))):
            yield f"payout {tag} suffix {len(extra)}", [replace(call, data=call.data + extra)], None, state
        for label, bad in (
            ("unsigned", replace(call, signed=())),
            ("too much", withdrawal(tag, 28)),
            ("read-only market", replace(call, writable=(source, vault))),
            ("short data", replace(call, data=call.data[:-1])),
            ("truncated roles", replace(call, keys=call.keys[:-1])),
            ("extra role", replace(call, keys=call.keys + (other,))),
            ("outer alias", replace(call, keys=call.keys[:3] + (vault,) + call.keys[4:])),
            ("wrong mint", replace(call, keys=call.keys[:4] + (other, vault, TOKEN))),
            ("wrong vault", replace(call, keys=call.keys[:5] + (other, TOKEN),
                                    writable=(market, source, other))),
            ("foreign program", replace(call, keys=call.keys[:-1] + (other,))),
        ):
            yield f"payout {tag} {label}", [bad], 0, state
        for missing in (source, vault):
            short = dict(state)
            del short[missing]
            yield f"payout {tag} absent role {call.keys.index(missing)}", [call], 0, short
        for target, offset in ((dex, 0), (market, 0), (market, 47)):
            data = bytearray(state[target].data)
            data[offset] ^= 1
            yield f"payout {tag} corrupt {call.keys.index(target)} byte {offset}", [call], 0, {
                **state, target: account(data)}
        for invalid in (False, True):
            wrong = next(b for b in range(256) if b != bump and
                         (derive_vault(dex, b, pid) is None) == invalid)
            book = state[dex].data
            yield f"payout {tag} {'invalid' if invalid else 'different'} PDA", [call], 0, {
                **state, dex: account(book[:4] + bytes([wrong]) + book[5:])}

    # The stored bump is authoritative, even when another bump is canonical.
    second, key = next((b, k) for b in range(256) if b != bump
                       and (k := derive_vault(dex, b, pid)) is not None)
    state = payout_state(9)
    record = bytearray(state[dex].data)
    record[4], record[40:72] = second, bytes(key)
    state[dex] = account(record)
    state[key] = token(key, 50)
    del state[vault]
    alt = replace(withdrawal(9), keys=(dex, market, owner, source, mint, key, TOKEN),
                  writable=(market, source, key))
    yield "payout stored noncanonical bump", [alt], None, state

    yield "create fund reclaim", [terms(), pay(8), pay(24), withdrawal(9, 20),
                                  withdrawal(25, 20, other)], None, initialized()
    yield "rollback both pot directions", [terms(), pay(8), withdrawal(9, 20),
                                          withdrawal(9, 1)], 3, initialized()
    yield "resolve then claim all", [resolve, withdrawal(21, 0)], None, payout_state(21, status=1)


def collateral_cases(call, other, initialized, account):
    dex, portfolio, owner, *_ = call.keys

    def before(capital=40, locked=8, initial=38, active=0, side=0, place=7):
        state = initialized()
        data = bytearray(state[portfolio].data)
        data[104:136] = pack("<4Q", capital, locked, 9, initial)
        for index in range(8):
            base = 136 + 96 * index
            data[base+2:base+96] = b"\xad" * 94
            if index == place:
                data[base:base+2] = bytes([active, side])
        state[portfolio] = account(data)
        return state

    yield "collateral exact margin", [call], None, before()
    yield "collateral below margin", [call], 0, before(initial=39)
    yield "collateral free depleted", [call], None, before(capital=10, initial=8)
    yield "collateral insufficient free", [call], 0, before(capital=9, initial=0)
    yield "collateral aggregate maximum", [call], None, before(capital=U64, locked=10, initial=U64)
    yield "collateral aggregate overflow", [call], 0, before(capital=U64, locked=11)
    yield "collateral second debit fails", [call, call], 1, before()
    yield "collateral zero", [replace(call, data=pack("<BQ", 7, 0))], 0, before(active=1, side=2)
    yield "collateral suffix", [replace(call, data=call.data + b"x")], None, before()
    yield "collateral missing owner signature", [replace(call, signed=())], 0, before()
    yield "collateral wrong owner", [replace(call, signed=(other,), keys=(
        dex, portfolio, other, *call.keys[3:]))], 0, before()
    for i in range(8):
        yield f"active leg {i} missing market", [call], 0, before(active=1, side=1 + i % 2, place=i)
        yield f"inactive leg {i}", [call], None, before(active=0, side=2, place=i)
        yield f"flat leg {i}", [call], None, before(active=1, side=0, place=i)
    yield "stale nonstandard leg before debt", [call], 0, before(capital=0, active=2, side=3)
    new = Call(b"\x05", (dex, portfolio, owner), (portfolio, owner), (portfolio,))
    fund = replace(call, data=pack("<BQ", 6, 10))
    state = before(active=1, side=2)
    state[portfolio] = account(bytes(4) + state[portfolio].data[4:])
    yield "initialize fund withdraw", [new, fund, call], None, state
    yield "initialize fund rollback", [new, fund, call, call], 3, state


def error_gaps(histories):
    """Keep intentionally distinct preflight errors outside strict matches."""
    for name, calls, _, state in histories:
        if name in {"deposit 6", "deposit 8", "deposit 24", "payout 9", "payout 21", "payout 25",
                    "collateral exact margin"}:
            call, = calls
            payout = name.startswith(("payout", "collateral"))
            for role, index in (("destination" if payout else "source", 3), ("vault", 5)):
                writes = tuple(k for k in call.writable if k != call.keys[index])
                yield "readonly", f"{name} readonly {role}", [replace(call, writable=writes)], state
            absent = (0, 1) if payout else (1,)
        elif name in {"create dirty market", "initialize dirty", "release lock 0", "final claim mask 0"}:
            absent = (0, 1)
        elif name in {"distribute mask 7", "one slot stale", "preserve every position"}:
            absent = (0,)
        else:
            continue
        for index in absent:
            initial = dict(state)
            del initial[calls[0].keys[index]]
            yield "absent", f"{name} absent role {index}", calls, initial
