"""One-market signed trade histories with seeded positions at every index."""
from dataclasses import replace
from struct import pack, pack_into

from solders.account import Account
from solders.pubkey import Pubkey

from market_model import MAX
from oracle import Call
from position_cases import leg


def trade_cases(dex, market, bid, buyer, seller, pid, balance, now):
    ask = Pubkey.new_unique()
    keys = dex, bid, ask, buyer, seller, market

    def order(qty, price=0, a=0, b=0):
        roles = keys if qty >= 0 else (dex, ask, bid, seller, buyer, market)
        return Call(pack("<BBBQQ", 11, a, b, abs(qty), price), roles, (buyer, seller), (bid, ask, market))

    def trial(name, calls, fail=None, *, positions=(0, 0), places=(0, 0), cap=(10000, 10000),
              updates=(), fees=0, since=now, premium=0, speed=0, status=0, last=now):
        zero = 2**62
        m = bytearray(472)
        pack_into("<4sB3xQ32s", m, 0, b"MKTP", status, 1, bytes(dex))
        pack_into("<14Q", m, 208, 380, 80, 1, fees, 500, 10**13, 1, 100, (500 << 32) + (speed << 48),
                  1_000_000, last, zero + premium, zero, zero)
        pack_into("<2Q", m, 440, since, zero)
        oi = sum(max(0, n) for n in positions), sum(max(0, -n) for n in positions)
        pack_into("<5Q", m, 320, *oi, *oi, sum(bool(n) for n in positions))
        data = {dex: bytearray(b"PDEX" + bytes(76)), market: m}
        for account, authority, units, place, free in zip(
                (bid, ask), (buyer, seller), positions, places, cap, strict=True):
            row = bytearray(904)
            pack_into("<4s4x32s32s32xQ", row, 0, b"PFLO", bytes(dex), bytes(authority), free)
            if units:
                mm, im = ((abs(units)*rate + 9999)//10000 for rate in (80, 380))
                pack_into("<3Q", row, 112, mm, mm, im)
                at = 136 + place*96
                row[at:at+96] = leg(market, 1 if units > 0 else 2, abs(units), mm=mm, im=im, lock=mm)
            data[account] = row
        for key, at, change in updates:
            patch = pack("<Q", change) if isinstance(change, int) else change
            data[key][at:at+len(patch)] = patch
        before = {key: Account(balance, bytes(row), pid) for key, row in data.items()}
        for key in (buyer, seller):
            before[key] = Account(balance, b"", Pubkey.default())
        return "trade " + name, calls, fail, before

    open_pair = order(1000)
    close = order(-1000, 0, 1, 1)
    yield trial("open", [open_pair])
    def credit(pool, insurance, fronted=0, rate=5000):
        return [(market, 6, pack("<H", rate)), (market, 360, pool),
                (market, 368, insurance), (market, 384, fronted)]

    overflow = credit(MAX, 2)
    yield trial("pool overflow open", [open_pair], 0, updates=overflow)
    yield trial("pool overflow check", [order(0)], 0, updates=overflow)
    yield trial("pool overflow stale close", [order(1000, 0, 1, 1)], 0,
                positions=(-1000, 1000), last=now-101, updates=overflow)
    yield trial("pool overflow wind down close", [open_pair], 0,
                positions=(-1000, 1000), status=1, updates=overflow)
    yield trial("pool overflow lending quotient", [open_pair], 0, updates=credit(0, MAX, 0, 10001))
    yield trial("price before pool", [order(1000, 1030001)], 0, updates=overflow)
    yield trial("cache before pool", [order(0)], 0, positions=(1000, -1000),
                updates=overflow+[(ask, 136+72, 7)])
    yield trial("pool exact capacity", [open_pair], updates=credit(MAX-1, 2))
    yield trial("pool round down", [order(0)], updates=credit(MAX, 1))
    yield trial("pool saturated insurance", [open_pair], updates=credit(MAX, MAX, MAX, 10000))
    yield trial("pool bounded by insurance", [open_pair], updates=credit(MAX-2, 2, 0, 20000))
    yield trial("increase and reduce", [open_pair, order(200), order(-300)])
    yield trial("close both", [open_pair, close])
    yield trial("reverse both", [open_pair, order(-1351)])
    yield trial("fee premium above", [order(1000, 1010000)], fees=20)
    yield trial("fee premium below", [order(1000, 990000)], fees=20)
    yield trial("fee repeated", [order(17, 1000101), order(2, 990000), order(-19)], fees=8)
    yield trial("check only", [open_pair, order(0, 2**64-1)])
    yield trial("check empty", [order(0)])
    yield trial("first fill at price band", [order(999, 1030000)])
    yield trial("one atom", [order(1, 999999)])
    yield trial("empty header reset", [order(0)], updates=[(bid, 120, 99), (ask, 112, 989)])
    yield trial("initial margin exact", [open_pair], cap=(38, 38))
    yield trial("late invalid second order", [open_pair, order(1, 0, 1)], 1)
    yield trial("late failed margin", [open_pair, order(1)], 1, cap=(38, 38))
    yield trial("rollback after close", [open_pair, close, order(1000, 1100000)], 2)
    yield trial("outside band", [order(1000, 1030001)], 0)
    yield trial("price overflow", [order(1000, 10**12+1)], 0)
    yield trial("reduce buyer", [order(1000, 0, 1)], 0)
    yield trial("reduce seller", [order(1000, 0, 0, 1)], 0)
    yield trial("stale", [open_pair], 0, last=now-101)
    yield trial("last young", [open_pair], last=now-100)
    yield trial("future observation", [open_pair], last=now+1)
    yield trial("stale close", [order(1000, 0, 1, 1)], positions=(-1000, 1000), last=now-101)
    yield trial("wind down close", [open_pair], positions=(-1000, 1000), status=1)
    yield trial("wind down open", [open_pair], 0, status=1)
    yield trial("resolved", [open_pair], 0, status=2)
    yield trial("gap close", [order(1000, 1120000)], positions=(-1000, 1000))
    yield trial("long transfer", [open_pair], positions=(0, 1000), places=(0, 6))
    yield trial("short transfer", [open_pair], positions=(-1000, 0), places=(7, 0))
    yield trial("partial transfer", [open_pair], positions=(-700, 300), places=(2, 5), fees=20)
    yield trial("open above max", [order(10**13+1)], 0)
    yield trial("market cap exact", [order(10**13)], cap=(10**15, 10**15))
    yield trial("price movement wide", [order(10**12, 103000000000)], cap=(10**17, 10**17),
                updates=[(market, 280, 10**11)])
    yield trial("funding fades", [order(15, 1010000)], positions=(800, -300), fees=20,
                premium=4*10**10, since=now-30, speed=100, last=now-25)
    yield trial("funding negative", [order(15, 999000)], positions=(800, -300), fees=20,
                premium=-(4*10**10), since=now-30, speed=100, last=now-25)
    yield trial("premium reaches zero", [order(2)], positions=(2000, -2000), fees=20,
                premium=10**9, since=now-100, speed=10, last=now-99)
    for i in range(8):
        for label, amount in (("add", -200), ("reduce", 300), ("close", 1000), ("flip", 1050)):
            yield trial(f"{label} {i}", [order(amount)], positions=(-1000, 1000), places=(i, 7-i))
    for label, change in (
        ("mark zero", (market, 280, 0)), ("number zero", (market, 8, 0)),
        ("wrong market DEX", (market, 16, bytes(buyer))), ("wrong DEX", (bid, 8, bytes(seller))),
        ("foreign buyer", (bid, 40, bytes(seller))), ("foreign seller", (ask, 40, bytes(buyer))),
        ("bad dex marker", (dex, 0, b"BADT")), ("bad market marker", (market, 0, b"BADT")),
        ("bad portfolio marker", (ask, 0, b"BADT")),
        ("OI cap", (market, 248, 19)), ("leg overflow", (market, 352, MAX)),
    ):
        yield trial(label, [open_pair], 0, updates=[change])
    yield trial("fee overflow", [open_pair], 0, fees=1, updates=[(market, 400, MAX)])
    yield trial("one short on initial", [open_pair], 0, cap=(1000, 37))
    yield trial("cash short", [order(1000, 1030000)], 0, cap=(10, 1000))
    for label, change in (
        ("no buyer", dict(signed=(seller,))), ("no seller", dict(signed=(buyer,))),
        ("same signer", dict(keys=(*keys[:4], buyer, market), signed=(buyer,))),
        ("same portfolio", dict(keys=(dex, bid, bid, buyer, seller, market))),
        ("market readonly", dict(writable=(bid, ask))),
        ("buyer readonly", dict(writable=(market, ask))),
        ("short order", dict(data=open_pair.data[:-1])),
    ):
        yield trial(label, [replace(open_pair, **change)], 0)
    for count in (1, 18, 289):
        padded = replace(open_pair, data=open_pair.data+bytes([255])*count)
        yield trial(f"ignored suffix {count}", [padded])
    yield trial("unknown market", [open_pair], 0, positions=(1000, 0),
                updates=[(bid, 152, bytes(dex))])
    yield trial("duplicate leg", [open_pair], 0, positions=(1000, 0),
                updates=[(bid, 232, leg(market))])
    # Retain the exact former exclusion as a strict comparison.
    yield trial("nonzero matcher", [open_pair], positions=(-1000, 1000), status=1,
                updates=[(bid, 72, 1)])
    matchers = [(bid, 72, bytes(range(32))), (ask, 72, bytes(reversed(range(32))))]
    for i, j in ((0, 0), (0, 7), (7, 0)):
        yield trial(f"matched close {i} {j}", [open_pair], positions=(-1000, 1000),
                    places=(i, j), updates=matchers)
    yield trial("matched close and reopen", [open_pair, close, order(-21)], updates=matchers)
    yield trial("matched close and rollback", [open_pair, close, order(1000, 1100000)], 2,
                updates=matchers)


def trade_limits(images, wallets, program, balance, now, *, supported=()):
    """Pin known differences without mixing them into successful coverage."""
    from solders.instruction import AccountMeta, Instruction
    from solders.litesvm import LiteSVM
    from solders.transaction import Transaction
    from solders.transaction_metadata import FailedTransactionMetadata
    from solders.transaction_status import (
        InstructionErrorCustom, InstructionErrorFieldless, TransactionErrorInstructionError,
    )

    payer, dex, bid, buyer, seller, market = wallets
    fixtures = {name: (calls[0], before) for name, calls, _, before in
                trade_cases(dex, market, bid, buyer, seller, program, balance, now)}
    opening, original = fixtures["trade open"]
    ask = opening.keys[2]
    close, positioned = fixtures["trade wind down close"]

    def edit(state, key, at, value):
        data = bytearray(state[key].data)
        pack_into("<Q", data, at, value)
        return {**state, key: Account(balance, bytes(data), program)}

    other = Pubkey.new_unique()
    extra = edit(original, market, 8, 2)[market]
    third = Pubkey.new_unique()
    three = replace(opening, keys=opening.keys+(other, third), writable=opening.writable+(other, third),
                    data=opening.data+opening.data[1:]*2)
    all_markets = {**original, other: extra, third: edit(original, market, 8, 3)[market]}
    cases = [
        ("third market", three, all_markets, InstructionErrorFieldless.InvalidArgument),
        ("pending settlement", close, edit(positioned, market, 312, 2**62+10**10), InstructionErrorCustom(201)),
        ("side cut", close, edit(positioned, market, 328, 999), InstructionErrorCustom(201)),
    ]
    for name, call, initial, error in cases:
        receipts = []
        accounts = [AccountMeta(k, k in call.signed, k in call.writable) for k in call.keys]
        ix = Instruction(program, call.data, accounts)
        tx = None
        for rootbit, image in zip((True, False), images, strict=True):
            vm = LiteSVM()
            vm.warp_to_slot(now)
            vm.add_program(program, image)
            vm.airdrop(payer, 10**9)
            for key, account in initial.items():
                vm.set_account(key, account)
            if tx is None:
                signers = [wallets[key] for key in (payer, buyer, seller)]
                tx = Transaction.new_signed_with_payer([ix], payer, signers, vm.latest_blockhash())
            result = vm.send_transaction(tx)
            failed = isinstance(result, FailedTransactionMetadata)
            assert failed == (rootbit and name not in supported), (name, rootbit, result)
            meta = result.meta() if failed else result
            assert not any(meta.inner_instructions())
            assert not any(line.startswith("Program log:") for line in meta.logs())
            assert vm.get_balance(payer) == 10**9 - meta.fee()
            if failed:
                assert result.err() == TransactionErrorInstructionError(0, error), (name, result.err())
                assert all(vm.get_account(key) == account for key, account in initial.items())
            else:
                assert vm.get_account(bid) != initial[bid] and vm.get_account(ask) != initial[ask]
                if other in initial:
                    assert vm.get_account(other) != extra
                    assert vm.get_account(third) != all_markets[third]
                receipts.append((meta.fee(), meta.return_data(), [vm.get_account(k) for k in initial]))
        if name in supported:
            assert receipts[0] == receipts[1], name
    assert set(supported) <= {name for name, *_ in cases}
    if len(cases) == len(supported):
        print("The three former trade exclusions now match Lean.")
    else:
        print("Separate unsupported trade histories, Lean accepts and Rootbit rolls back", len(cases)-len(supported))
