"""Signed takeover scenarios shared by the isolated and linked Core checks."""
from dataclasses import replace
from pathlib import Path
from struct import pack, pack_into

from solders.account import Account
from solders.pubkey import Pubkey

from market_model import MAX
from oracle import Call
from position_cases import leg
from takeover_model import margins

SOURCE = Path(__file__).with_name("takeover.root").read_text(encoding="utf-8")
TAKEOVER_ROUTES = [(15, SOURCE)]
TAKEOVER_ERRORS = {
    "instruction": "InvalidInstructionData",
    "accounts": "NotEnoughAccountKeys",
    "extra_accounts": "InvalidArgument",
    "signer.owner": "MissingRequiredSignature",
    "owner.dex": "IllegalOwner",
    "size.dex": "InvalidAccountData",
    "duplicate.takeover_books": "InvalidArgument",
    "alias.taker.loser": "InvalidArgument",
    "custom.32": "InvalidAccountData",
    "custom.34": "ArithmeticOverflow",
    "custom.35": "InvalidArgument",
    "custom.50": "InvalidInstructionData",
    "custom.51": "IllegalOwner",
}
for role in ("market", "loser", "taker"):
    TAKEOVER_ERRORS["owner." + role] = "IllegalOwner"
    TAKEOVER_ERRORS["size." + role] = "InvalidAccountData"
    TAKEOVER_ERRORS["mut." + role] = "InvalidAccountData"


def takeover_cases(dex, market, loser, owner, other, pid, balance, now):
    taker = Pubkey.new_unique()
    books = [market] + [Pubkey.new_unique() for _ in range(15)]

    def order(qty=MAX, count=1, at=0):
        amounts = [0] * count
        if count:
            amounts[at] = qty
        return Call(pack("<B" + "Q" * count, 15, *amounts),
                    (dex, loser, taker, owner, *books[:count]), (owner,),
                    (loser, taker, *books[:count]))

    def trial(name, calls=None, fail=None, *, slots=(0, 0), size=100000, existing=0,
              side=1, locked=200, capital=10000, mark=10**6, minimum=1, fee=10, cut=0,
              other_x=(), other_y=(), count=1, at=0, gain=0, taker_gain=0, owed=0, pool=0,
              updates=(), foreign=None):
        first = order(count=count, at=at)
        data = {dex: bytearray(b"PDEX" + bytes(76))}
        for j, key in enumerate(books[:count]):
            m = bytearray(472)
            pack_into("<4s4xQ32s", m, 0, b"MKTP", j + 1, bytes(dex))
            pack_into("<14Q", m, 208, 380, 80, fee, 17, 500, 10**13, minimum, 100, 500 << 32,
                      mark, now, 2**62 + 100, 2**62 + 321, 2**62 - 876)
            oi = [1_000_000, 1_000_000]
            if j == at:
                oi[side - 1] += size + max(existing, 0)
            basis = oi.copy()
            if j == at:
                oi[side - 1] -= cut
            n = 2 + (j in other_x) + (j in other_y) + (j == at) * (bool(size) + bool(existing))
            pack_into("<9Q", m, 320, *oi, *basis, n, pool, 0, owed, 0)
            pack_into("<2Q", m, 440, now - 10, 2**62 + 200)
            data[key] = m

        for trader, authority, primary, slot, additional, unpaid in (
                (loser, other, size, slots[0], other_x, gain),
                (taker, owner, existing, slots[1], other_y, taker_gain)):
            row = bytearray(904)
            pack_into("<4s4x32s32s32sQ", row, 0, b"PFLO", bytes(dex), bytes(authority),
                      bytes(other), capital if trader == taker else 0)
            entries = [(market_index, place, 1000, 0) for place, market_index in enumerate(additional)]
            if primary or unpaid:
                entries.append((at, slot, primary, unpaid))
            sums = [0, 0, 0]
            for j, loc, qty, credit in entries:
                key = books[j]
                direction = (side if qty > 0 else 3 - side) if qty else 0
                mm, im = margins(data[key], direction, abs(qty))
                held = locked if j == at and trader == loser else mm
                index = (2**62 + 321 if direction == 1 else 2**62 - 876) if qty else 0
                start = 136 + loc * 96
                row[start:start + 96] = leg(key, direction, abs(qty), credit, mm, im, held, index, j + 1)
                sums = [old + value for old, value in zip(sums, (held, mm, im), strict=True)]
            pack_into("<3Q", row, 112, *sums)
            data[trader] = row
        for key, off, value in updates:
            change = pack("<Q", value) if isinstance(value, int) else value
            data[key][off:off + len(change)] = change
        before = {k: Account(balance, bytes(v), other if k == foreign else pid) for k, v in data.items()}
        for key in (owner, other):
            before[key] = Account(balance, b"", Pubkey.default())
        return "takeover " + name, calls or [first], fail, before

    first = order()
    for n in range(1, 17):
        j = 3 % n
        extra = [i for i in range(n) if i != j]
        yield trial(f"ordered {n} books", count=n, at=j, slots=(7, 7), cut=37 * n, side=1 + n % 2,
                    other_x=tuple(extra[:7]), other_y=tuple(extra[-7:]))
    yield trial("duplicate slot", slots=(1, 0), other_x=(0,), fail=0)
    yield trial("stale extra market", count=2, updates=[(books[1], 288, now - 101)])
    yield trial("old resolved taker market", count=2, other_y=(1,),
                updates=[(books[1], 288, now - 101), (books[1], 4, b"\x02")])
    yield trial("position count overflow", updates=[(market, 352, MAX)], fail=0)
    yield trial("notional overflow", updates=[(market, 328, MAX)], mark=10**7, fail=0)
    yield trial("empty records", [order(0, 0)], 0, size=0, locked=0)
    for off in (200, 208, 216, 224):
        yield trial(f"dormant value {off}", updates=[(taker, off, 1)], fail=0)
    yield trial("lower bound exactly", [order(858)])
    yield trial("below lower bound", [order(857)], 0)
    yield trial("twice the lower bound left", [order(100000 - 2 * 858)], locked=0)
    yield trial("below double remainder", [order(100000 - 2 * 858 + 1)], 0, locked=0)
    yield trial("just at initial", fee=80, capital=3600)
    yield trial("one below initial", fee=80, capital=3599, fail=0)
    yield trial("minimum percent floor", fee=80, count=2, slots=(1, 0), other_x=(1,),
                locked=480, owed=400, updates=[(loser, 200, 320)], fail=0)
    yield trial("below percent floor", fee=80, count=2, slots=(1, 0), other_x=(1,),
                locked=479, owed=400, updates=[(loser, 200, 321)])
    yield trial("freshness discounts other gains", count=2, slots=(1, 0), other_x=(1,),
                locked=480, owed=400, updates=[(loser, 200, 320), (books[1], 288, now - 101)])
    yield trial("other credit at initial", fee=80, count=2, other_y=(1,), owed=400, pool=200,
                capital=3530, updates=[(taker, 200, 200)])
    yield trial("one credit too little", fee=80, count=2, other_y=(1,), owed=400, pool=200,
                capital=3529, updates=[(taker, 200, 200)], fail=0)
    yield trial("credit cannot fund lock", fee=80, count=2, other_y=(1,), owed=10000, pool=5000,
                capital=599, updates=[(taker, 200, 5000)], fail=0)
    yield trial("insurance credit without payment", fee=80, taker_gain=200, owed=400,
                capital=3500, updates=[(market, 6, pack("<H", 5000)), (market, 368, 400)])
    yield trial("payable in part", gain=25, owed=100, pool=76, fail=0)
    yield trial("not yet payable", gain=25, owed=100, pool=75)
    yield trial("flat taker reuses last", slots=(4, 7), taker_gain=2, owed=20)
    yield trial("wide notional and previous cut", size=10**13, mark=10**12, cut=123456789, capital=10**18)
    yield trial("zero fee with cut", fee=0, side=2, cut=120001, existing=1120)
    yield trial("zero active count", updates=[(market, 352, 0)], fail=0)
    yield trial("aggregate overflow", capital=MAX, fail=0)
    yield trial("malformed book number", updates=[(market, 8, 0)], fail=0)
    yield trial("fully occupied pair", count=8, at=7, slots=(7, 7),
                other_x=tuple(range(7)), other_y=tuple(range(7)), existing=10000)
    yield trial("taker at capacity", count=9, at=8, other_y=tuple(range(8)), fail=0)
    yield trial("loser absent", size=0, locked=0, fail=0)
    yield trial("two underfunded requests", [replace(order(count=2), data=pack("<BQQ", 15, 10000, 1000))],
                0, count=2, slots=(1, 0), other_x=(1,), updates=[(loser, 224, 0), (loser, 112, 200)])
    yield trial("market owner alias", [replace(first, keys=(dex, loser, taker, owner, owner))], 0)
    yield trial("wrong book marker", updates=[(market, 0, b"ZZZZ")], fail=0)
    yield trial("wrong loser marker", updates=[(loser, 0, b"ZZZZ")], fail=0)
    yield trial("wrong taker marker", updates=[(taker, 0, b"ZZZZ")], fail=0)
    yield trial("wrong DEX marker", updates=[(dex, 0, b"ZZZZ")], fail=0)
    yield trial("late suffix rollback", [order(10000), replace(first, data=first.data + b"x")], 1)
    yield trial("late dust request", [order(10000), order(1)], 1)
    yield trial("late already transferred", [first, first], 1, locked=1)
    yield trial("clamped")
    yield trial("partial", [order(10000)])
    yield trial("whole", locked=0)
    yield trial("fee equals maintenance", fee=80)
    yield trial("fee exceeds maintenance", fee=200)
    yield trial("fee capped by lock", locked=5)
    yield trial("no fee", fee=0)
    yield trial("short position", side=2)
    yield trial("short and same side", side=2, existing=10000)
    yield trial("price and margin rounding", mark=987661, fee=17, minimum=2)
    yield trial("minimum dominates", minimum=900, locked=400)
    yield trial("cut side", cut=55555)
    yield trial("cut side partial", [order(12347)], cut=55555, existing=123)
    yield trial("short cut whole", side=2, cut=10101, locked=1)
    yield trial("flat gain record", fee=80, gain=1, owed=300)
    yield trial("credit toward initial", fee=80, taker_gain=200, owed=400, pool=200, capital=3500)
    yield trial("floor overrides gains", fee=80, gain=10, owed=1000, count=2,
                slots=(1, 0), other_x=(1,), updates=[(loser, 200, 900)])
    for index in range(8):
        yield trial(f"slots {index}", slots=(index, 7 - index), existing=2000)
    yield trial("opening next slot", count=2, at=1, other_y=(0,))
    yield trial("earlier book", count=2, at=0, slots=(1, 1), other_x=(1,), other_y=(1,), existing=7)
    yield trial("last book", count=16, at=15, slots=(7, 7), other_x=tuple(range(7)),
                other_y=tuple(range(7, 14)))
    yield trial("consecutive", [order(10000), first])
    yield trial("late rollback", [first, first], 1)
    yield trial("healthy", locked=800, fail=0)
    yield trial("gains protect lock", gain=300, locked=500, owed=300, fail=0)
    yield trial("payable gain", gain=50, owed=50, pool=50, fail=0)
    yield trial("zero request", [order(0)], 0)
    yield trial("too small", [order(1)], 0)
    yield trial("remainder too small", [order(99000)], 0, locked=0)
    yield trial("opposite side", existing=-100, fail=0)
    yield trial("insufficient initial", capital=1500, fail=0)
    yield trial("insufficient maintenance", capital=0, fail=0)
    yield trial("cash before top up", updates=[(loser, 104, 1)], fail=0)
    yield trial("stale", updates=[(market, 288, now - 101)], fail=0)
    yield trial("oldest young price", updates=[(market, 288, now - 100)])
    yield trial("stale other exposure", count=2, other_y=(1,), updates=[(books[1], 288, now - 101)], fail=0)
    yield trial("winding down", updates=[(market, 4, b"\x01")], fail=0)
    yield trial("wrong counter", updates=[(loser, 192, 0)], fail=0)
    yield trial("wrong maintenance", updates=[(loser, 208, 799)], fail=0)
    yield trial("wrong initial", updates=[(loser, 216, 3799)], fail=0)
    yield trial("wrong market key", updates=[(loser, 152, bytes(other))], fail=0)
    yield trial("missing market", updates=[(loser, 144, 77)], fail=0)
    yield trial("wrong DEX", updates=[(market, 16, bytes(other))], fail=0)
    yield trial("wrong holder", updates=[(taker, 40, bytes(other))], fail=0)
    yield trial("unsigned", [replace(first, signed=())], 0)
    yield trial("aliased roles", [replace(first, keys=(dex, taker, taker, owner, market))], 0)
    for role, key in (("DEX", dex), ("loser", loser), ("taker", taker), ("book", market)):
        yield trial(f"foreign {role}", foreign=key, fail=0)
        if key != dex:
            writable = tuple(k for k in first.writable if k != key)
            yield trial(f"readonly {role}", [replace(first, writable=writable)], 0)
    yield trial("short input", [replace(first, data=first.data[:-1])], 0)
    yield trial("suffix", [replace(first, data=first.data + b"x")], 0)
    yield trial("no books", [order(0, 0)], 0)
    yield trial("repeated book", [replace(order(count=2), keys=(*first.keys, market))], 0)
    yield trial("unsorted books", [replace(order(count=2), keys=(*first.keys[:4], books[1], market))], 0, count=2)
    yield trial("two requests", [replace(order(count=2), data=pack("<BQQ", 15, 10000, 10000))], 0, count=2)
    yield trial("pool overflow", fail=0, pool=MAX,
                updates=[(market, 6, pack("<H", 5000)), (market, 368, 2)])


def verify_takeover(rootbit_elf, lean_elf):
    from check import DEPOSIT, SLOT, Keypair, replay
    wallets = {k.pubkey(): k for k in (Keypair.from_seed(bytes([n]) * 32) for n in range(1, 6))}
    payer, dex, loser, owner, other = wallets
    market, pid = Pubkey.new_unique(), Pubkey.new_unique()
    rows = []
    for name, calls, fail, initial in takeover_cases(dex, market, loser, owner, other, pid, DEPOSIT, SLOT):
        units = replay(name, calls, fail, initial, pid, wallets, payer, loser, (rootbit_elf, lean_elf))
        rows.append((name, fail, *units))
    return rows
