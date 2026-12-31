"""Strict Lean differential for direct trading across settlement and several books."""
from dataclasses import replace
from random import Random
from struct import pack, pack_into

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import InstructionErrorCustom, TransactionErrorInstructionError

from market_model import MAX
from trade_cases import trade_cases

SLOT = 500_000_000
BALANCE = 10**8
ZERO = 2**62


def histories(wallets, pid):
    _, dex, bid, buyer, seller, market = wallets
    fixtures = {name: (calls[0], initial) for name, calls, _, initial in
                trade_cases(dex, market, bid, buyer, seller, pid, BALANCE, SLOT)}
    opening, empty = fixtures["trade open"]
    closing, positioned = fixtures["trade wind down close"]
    ask = opening.keys[2]

    def trial(name, calls, before, *changes, fail=None):
        state = dict(before)
        for key, offset, value in changes:
            old = state[key]
            row = bytearray(old.data)
            if isinstance(value, int):
                pack_into("<Q", row, offset, value)
            else:
                row[offset:offset + len(value)] = value
            state[key] = Account(old.lamports, bytes(row), old.owner)
        return name, calls, fail, state

    def order(quantity, price=0, reduce=0):
        return replace(opening, data=pack("<BBBQQ", 11, reduce, reduce, quantity, price))

    active = market, 4, b"\x00"
    gain = market, 312, ZERO + 10**10
    loss = market, 304, ZERO - 10**10
    cut = market, 328, 999
    # Historical exclusions from trade_limits, kept byte-for-byte.
    yield trial("pending settlement", [closing], positioned, gain)
    yield trial("side cut", [closing], positioned, cut)
    # Even if the last trade closes every position, the wind-down slot
    # must have passed. A premature resolution reverts that trade too.
    resolve = replace(closing, data=b"\x10", keys=(market,), signed=(), writable=(market,))
    yield trial("close and resolve next slot", [closing, resolve], positioned, (market, 456, SLOT - 1))
    yield trial("close and resolve same slot", [closing, resolve], positioned, (market, 456, SLOT), fail=1)
    yield trial("active unpaid gain", [closing], positioned, active, gain)
    yield trial("release unpaid from pool", [closing], positioned, active, gain, (market, 360, 1000))
    yield trial("gain just short of payment", [closing], positioned, active, gain, (market, 360, 999))
    yield trial("insurance funds payment", [closing], positioned, active, gain,
                (market, 6, pack("<H", 5000)), (market, 368, 2000))
    yield trial("existing unpaid", [closing], positioned, active, (bid, 200, 17), (market, 376, 17))
    yield trial("existing payable", [closing], positioned, active,
                (bid, 200, 17), (market, 376, 17), (market, 360, 17))
    yield trial("debt after lock", [closing], positioned, active, loss)
    yield trial("debt exact", [closing], positioned, active, loss, (ask, 104, 992))
    yield trial("insufficient for debt", [closing], positioned, active, loss, (ask, 104, 991), fail=0)
    yield trial("loss pays gain", [closing], positioned, active, gain, loss)
    yield trial("debt nets gain", [closing], positioned, active, loss, (ask, 200, 1000), (market, 376, 1000))
    yield trial("fractional counter", [order(300)], positioned, active,
                (market, 304, ZERO - 1001), (market, 312, ZERO + 19999999))
    yield trial("cut long", [closing], positioned, active, (market, 320, 500))
    yield trial("cut both close", [order(777)], positioned, active, (market, 320, 777), (market, 328, 777))
    yield trial("cut both partial", [order(153)], positioned, active, (market, 320, 707), (market, 328, 706))
    yield trial("cut then flip", [order(1021)], positioned, active, (market, 320, 707), (market, 328, 706))
    yield trial("cut reduce-only", [order(1000, reduce=1)], positioned, active, cut, fail=0)
    yield trial("settle and reopen", [closing, opening], positioned, active, gain, loss)
    yield trial("unpaid then reopen", [closing, opening], positioned, active, gain)
    yield trial("late debt rollback", [closing, order(1, 10**12+1)], positioned, active, gain, loss, fail=1)
    yield trial("rollback from bad late close", [closing, order(1, reduce=1)], positioned, active, cut, fail=1)

    yield trial("outside price credits seller", [order(1, 1100000)], positioned, active, (ask, 104, 0))
    yield trial("outside price credits buyer", [order(1, 900000)], positioned, active, (bid, 104, 0))
    yield trial("lender recovers cash first", [closing], positioned, active, gain, loss,
                (market, 384, 400), (market, 368, 1600))
    yield trial("zero fill pending counter", [order(0)], positioned, active, gain, fail=0)
    yield trial("two opposite gains", [order(11)], positioned, active, gain, (market, 304, ZERO + 10**10),
                (market, 360, 1100))
    yield trial("both lose", [order(99)], positioned, active, loss, (market, 312, ZERO - 10**10))
    yield trial("fee and pending settlement", [order(1100, 1025000)], positioned, active, gain, loss, (market, 232, 15))
    yield trial("cut and fee with pending settlement", [order(1100, 1025000)], positioned, active, gain, loss,
                (market, 232, 15), (market, 320, 828), (market, 328, 827))
    yield trial("debt paid before gain", [order(777)], positioned, active, gain, loss, (market, 360, 9))
    yield trial("partial gain and no lending", [order(1250, 997000)], positioned, active, gain, (market, 360, 8))
    yield trial("price rollback after settlement", [order(123), order(2001, 1050000)], positioned, active,
                gain, loss, fail=1)

    # Distinct market numbers, noncontiguous active legs and partial closes.
    keys = [market] + [Pubkey.new_unique() for _ in range(16)]

    def multi(count, orders, reverse=False):
        roles = (dex, ask, bid, seller, buyer) if reverse else opening.keys[:5]
        data = b"\x0b" + b"".join(pack("<BBQQ", reduce, reduce, size, price)
                                for size, price, reduce in orders)
        assert len(data) == 1 + 18 * count
        return replace(opening, data=data, keys=(*roles, *keys[:count]),
                       writable=(bid, ask, *keys[:count]))

    def books(count):
        state = dict(empty)
        for n, key in enumerate(keys[1:count], 2):
            data = bytearray(empty[market].data)
            pack_into("<Q", data, 8, n)
            state[key] = Account(BALANCE, bytes(data), pid)
        return state

    steady = (1000, 0, 0)
    look = (0, 0, 0)
    three = multi(3, [steady] * 3)
    funded = books(3)
    yield trial("third market", [three], funded)
    yield trial("varying prices and fees", [multi(3, [(300, 1011000, 0), (600, 980000, 0), steady])],
                funded, (market, 232, 20), (keys[1], 232, 12), (keys[2], 232, 7))
    yield trial("price and fee reversal", [three, multi(3, [(1200, 980000, 0), look, (700, 1010000, 0)], True)],
                funded, (market, 232, 20), (keys[1], 232, 12), (keys[2], 232, 7))
    yield trial("open last only", [multi(3, [look, look, steady])], funded)
    yield trial("open empty middle", [multi(3, [steady, look, steady]), multi(3, [look, steady, look])], funded)
    yield trial("close middle and reuse", [three, multi(3, [look, steady, look], True), three], funded)
    yield trial("aggregate initial exact", [three], funded, (bid, 104, 114), (ask, 104, 114))
    yield trial("aggregate initial short", [three], funded, (bid, 104, 113), fail=0)
    yield trial("late price rollback", [three, multi(3, [steady, steady, (3, 10**12+1, 0)])], funded, fail=1)
    yield trial("late reduce rollback", [three, multi(3, [steady, steady, (1001, 0, 1)], True)], funded, fail=1)
    yield trial("last book stale", [three], funded, (keys[2], 288, SLOT - 101), fail=0)
    yield trial("last book stale unused", [multi(3, [steady, steady, look])], funded,
                (keys[2], 288, SLOT - 101))
    yield trial("fee overflow on last", [three], funded, (keys[2], 232, 1), (keys[2], 400, MAX), fail=0)
    yield trial("varying marks", [multi(3, [steady, (701, 2020000, 0), (999, 3070000, 0)])],
                funded, (keys[1], 280, 2_000_000), (keys[2], 280, 3_000_000))
    yield trial("eight active", [multi(8, [steady] * 8)], books(8))
    yield trial("sixteen passed", [multi(16, [steady, look] * 8)], books(16))
    yield trial("ninth active", [multi(9, [steady] * 9)], books(9), fail=0)
    yield trial("late debit after first book", [multi(3, [(1111, 1020000, 0), steady, steady])], funded,
                (bid, 104, 10), fail=0)
    yield trial("late debt rollback after second partial", [three, multi(3, [steady, steady, (1, 10**12 + 1, 0)])],
                funded, (market, 232, 50), (keys[1], 232, 25), (keys[2], 232, 1), fail=1)
    yield trial("seventeenth book", [multi(17, [steady] + 16 * [look])], books(17), fail=0)
    yield trial("market order before invalid price", [multi(3, [(2, 10**12 + 1, 0), look, look])],
                funded, (keys[2], 8, 1), fail=0)


def execute(image, pid, wallets, calls, before, tx=None):
    payer = next(iter(wallets))
    vm = LiteSVM()
    vm.warp_to_slot(SLOT)
    vm.add_program(pid, image)
    vm.airdrop(payer, 10**9)
    for key, account in before.items():
        vm.set_account(key, account)
    if tx is None:
        instructions = [Instruction(pid, c.data, [AccountMeta(k, k in c.signed, k in c.writable)
                                                  for k in c.keys]) for c in calls]
        signed = {key for c in calls for key in c.signed}
        signers = [v for k, v in wallets.items() if k == payer or k in signed]
        tx = Transaction.new_signed_with_payer(instructions, payer, signers, vm.latest_blockhash())
    result = vm.send_transaction(tx)
    failed = isinstance(result, FailedTransactionMetadata)
    meta = result.meta() if failed else result
    err = result.err() if failed else None
    assert vm.get_balance(payer) == 10**9 - meta.fee()
    assert not any(meta.inner_instructions())
    events = [line for line in meta.logs() if line.startswith("Program log:")]
    expected_events = []
    if not failed and calls[-1].data == b"\x10":
        gains = int.from_bytes(vm.get_account(calls[-1].keys[0]).data[376:384], "little")
        expected_events.append("Program log: " + ", ".join(map(hex, (16, SLOT, gains, 0, 0))))
    assert events == expected_events, (events, expected_events)
    after = {k: vm.get_account(k) for k in before}
    if failed:
        assert after == before
    return tx, (meta.fee(), err, meta.return_data()), after, meta.compute_units_consumed()


def variants(wallets, pid):
    """Vary economic inputs in one positioned pair with a deterministic seed."""
    _, (original,), _, before = next(histories(wallets, pid))
    _, bid, ask, _, _, market = original.keys
    rng = Random(3195)
    seen = set()
    for i in range(384):
        data = {key: bytearray(before[key].data) for key in (market, bid, ask)}
        book = data[market]
        book[4] = rng.choice((0, 0, 0, 1))
        pack_into("<H", book, 6, rng.choice((0, 1000, 5000, 10000)))
        for side in range(2):
            change = rng.choice((0, 0, 10**10, -10**10, 10**8, -10**8, 177000000))
            pack_into("<Q", book, 304 + 8 * side, ZERO + change)
            pack_into("<Q", book, 320 + 8 * side, rng.choice((1000, 1000, 3, 701, 778, 999)))
        pack_into("<Q", book, 232, rng.choice((0, 1, 80, 10)))
        pack_into("<Q", book, 360, rng.choice((0, 1, 99, 1000, 5000)))
        pack_into("<Q", book, 368, rng.choice((0, 1, 99, 1000, 5000)))
        pack_into("<Q", book, 384, rng.choice((0, 1, 88)))
        total = 0
        for key in (bid, ask):
            gain = rng.choice((0, 0, 5, 8, 10, 999, 1000))
            pack_into("<Q", data[key], 200, gain)
            pack_into("<Q", data[key], 104, rng.choice((0, 10, 1000, 10000)))
            total += gain
        pack_into("<Q", book, 376, total)
        size = rng.choice((1, 2, 7, 300, 700, 1000, 1222))
        price = rng.choice((0, 0, 1003000, 970000, 1020000, 950000, 1100000))
        call = replace(original, data=pack("<BBBQQ", 11, 0, 0, size, price))
        # Every other input is fixed. Deduplicate using the exact wire bytes.
        identity = call.data, bytes(book), bytes(data[bid]), bytes(data[ask])
        if identity in seen:
            continue
        seen.add(identity)
        state = dict(before)
        for key, row in data.items():
            state[key] = Account(BALANCE, bytes(row), pid)
        yield f"seed 3195 draw {i}", [call], None, state


def _compare(image, reference, source):
    """Replay exactly the same signed messages in isolated banks, Lean first."""
    wallets = {kp.pubkey(): kp for kp in (Keypair.from_seed(bytes([i]) * 32) for i in range(1, 7))}
    pid = Pubkey.new_unique()
    rows = []
    for name, calls, fail, before in source(wallets, pid):
        tx, expected, state, lean_cu = execute(reference, pid, wallets, calls, before)
        err = expected[1]
        if source is variants:
            # The pinned executable determines acceptance in this separate
            # differential sample. A runtime failure is never a valid oracle.
            if err is not None:
                assert isinstance(err, TransactionErrorInstructionError) and err.index == 0, (name, err)
                assert err.err in tuple(InstructionErrorCustom(code) for code in (101, 107, 108, 130)), (name, err)
                fail = 0
        if fail is None:
            assert err is None and state != before, (name, err)
        else:
            assert isinstance(err, TransactionErrorInstructionError) and err.index == fail, (name, err)
        _, observed, after, rootbit_cu = execute(image, pid, wallets, calls, before, tx)
        assert observed == expected, (name, observed, expected)
        for key, account in state.items():
            if after[key] != account:
                diff = [(i, a, b) for i, (a, b) in enumerate(zip(after[key].data, account.data))
                        if a != b]
                raise AssertionError((name, calls[0].keys.index(key), str(key), diff[:16]))
        rows.append((name, fail, rootbit_cu, lean_cu))
    return rows


def compare(image, reference):
    """Hand-selected cases have independent success and rollback expectations."""
    return _compare(image, reference, histories)


def compare_variants(image, reference):
    """Additional distinct economic inputs, with Lean as the sole oracle."""
    rows = _compare(image, reference, variants)
    assert len(rows) == 384 and sum(r[1] is None for r in rows) == 227
    return rows
