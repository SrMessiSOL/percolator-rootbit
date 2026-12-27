"""Signed scenarios for the 54c7ebe market and classical SPL wire contracts."""

from dataclasses import replace
from struct import pack

from solders.account import Account
from solders.pubkey import Pubkey

from oracle import Call

TOKEN = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
U64 = 2**64 - 1


def market_cases(dex, portfolio, owner, other, market, pid, balance, slot):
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
            market: account(bytes(4) + b"\x9f" * 452),
            portfolio: account(b"PFLO" + bytes(4) + bytes(dex) + bytes(owner) + bytes(832)),
            mint: account(bytes(44) + bytes([6, 1]) + bytes(36), TOKEN),
            source: token(owner, 200),
            vault: token(vault, 50),
        }

    def terms(im=1000, mm=600, liq=40, trade=7, move=100, oi=500, age=100, minimum=1,
              funding=0, front=0, reward=owner, insurance=owner, provider=other, rent=owner):
        data = pack("<B10Q", 2, im, mm, liq, trade, move, oi, age, minimum, funding, front)
        return replace(create, data=data + b"".join(map(bytes, (reward, insurance, provider, rent))))

    zero = Pubkey.default()
    yield "create dirty market", [terms()], None, initialized()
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
             mask=7, occupied=None):
        state = initialized()
        data = bytearray(b"MKTP" + bytes([status]) + b"\xa5" * 451)
        data[16:48] = bytes(dex)
        for bit, pos in enumerate((80, 112, 144)):
            data[pos:pos + 32] = bytes(31) + bytes([(mask >> bit) & 1])
        data[264:272] = pack("<Q", 30)
        data[288:296] = pack("<Q", slot - 31)
        data[320:408] = pack("<11Q", 0, 0, 0, 0, 0, pool, insurance, gains, 11, buffer, rewards)
        if occupied is not None:
            data[occupied + 7] = 1
        state[market] = account(data)
        return state

    yield "wind down then resolve", [down, resolve], None, live(status=0)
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


def error_gaps(histories):
    """Keep intentionally distinct preflight errors outside strict matches."""
    for name, calls, _, state in histories:
        if name in {"deposit 6", "deposit 8", "deposit 24"}:
            call, = calls
            for role, index in (("source", 3), ("vault", 5)):
                writes = tuple(k for k in call.writable if k != call.keys[index])
                yield "readonly", f"{name} readonly {role}", [replace(call, writable=writes)], state
            absent = (1,)
        elif name in {"create dirty market", "initialize dirty"}:
            absent = (0, 1)
        elif name in {"distribute mask 7", "one slot stale", "preserve every position"}:
            absent = (0,)
        else:
            continue
        for index in absent:
            initial = dict(state)
            del initial[calls[0].keys[index]]
            yield "absent", f"{name} absent role {index}", calls, initial
