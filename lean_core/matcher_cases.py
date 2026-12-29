"""Signed Lean Core vs Rootbit calls through a second, independently loaded ELF."""

from dataclasses import replace
from hashlib import sha256
from struct import pack, pack_into, unpack_from

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import (
    InstructionErrorCustom, InstructionErrorFieldless, TransactionErrorInstructionError,
)

from matcher import HERE
from oracle import Call
from trade_cases import trade_cases


SLOT = 500_000_000
RENT = 10**8
MAX = 2**64 - 1
MAGIC = int.from_bytes(b"MRET", "little")
IX = Pubkey.from_string("Sysvar1nstructions1111111111111111111111111")
DATA = InstructionErrorFieldless.InvalidAccountData
ARG = InstructionErrorFieldless.InvalidArgument
OWNER = InstructionErrorFieldless.IllegalOwner
INPUT = InstructionErrorFieldless.InvalidInstructionData


def responder(bulk=False):
    from rb.dispatch import bundle
    src = (HERE / ("matcher_bulk_responder.root" if bulk else "matcher_responder.root")).read_text(encoding="utf-8")
    return bundle([(2, src)], decode_first=True, trailing_inputs={src})


def cases(pid, program, user):
    dex, market, taker, owner, ctx = (Pubkey.new_unique() for _ in range(5))
    fixtures = {name: (orders[0].keys[2], state) for name, orders, _, state in
                trade_cases(dex, market, taker, user, owner, pid, RENT, SLOT)}
    keys = dex, taker, user, fixtures["trade open"][0], program, ctx, IX, market
    maker = keys[3]

    def order(qty=1000, *, limit=None, buys=1, reduce=0, empty=False):
        if limit is None:
            limit = 1_020_000 if buys else 980_000
        data = b"\x17" + (b"" if empty else pack("<BBQQ", reduce, buys, qty, limit))
        return Call(data, keys[:-1] if empty else keys, (user,), (taker, maker, ctx, market))

    buy, sell = order(), order(buys=0)

    def trial(name, calls=(buy,), error=None, *, invoked=None, fixture="open",
              price=1_000_000, amount=1000, seq=0, marker=MAGIC, mode=0, length=144,
              context_owner=program, chosen=ctx, changes=()):
        who, seed = fixtures["trade " + fixture]
        assert who == maker
        before = dict(seed)
        for account, at, replacement in [(maker, 72, bytes(chosen)), *changes]:
            row = bytearray(before[account].data)
            value = pack("<Q", replacement) if isinstance(replacement, int) else replacement
            row[at:at+len(value)] = value
            before[account] = Account(RENT, bytes(row), pid)
        data = bytearray(max(length, 144))
        pack_into("<Q", data, 8, seq)
        pack_into("<4Q", data, 112, marker, amount, price, mode)
        before[ctx] = Account(RENT, bytes(data[:length]), context_owner)
        failed = TransactionErrorInstructionError(len(calls)-1, error) if error is not None else None
        return name, calls, failed, before, len(calls) if invoked is None else invoked

    yield trial("no markets", [order(empty=True)])
    yield trial("zero order", [order(0, limit=0)])
    yield trial("zero after fill", [buy, order(0, limit=0)])
    yield trial("buy")
    yield trial("sell", [sell])
    yield trial("partial", amount=631)
    yield trial("buy at limit", price=1_020_000)
    yield trial("sell at limit", [sell], price=980_000)
    yield trial("noncanonical true", [order(buys=17)])
    yield trial("buy close sell", [buy, sell, sell])
    yield trial("sell close buy", [sell, buy, buy])
    yield trial("buy reduce", [sell, order(reduce=1)])
    yield trial("sell reduce", [buy, order(buys=0, reduce=1)])
    yield trial("open increase reverse", [buy, buy, sell, sell, sell])
    yield trial("nonce wrap", [sell, buy], seq=MAX)
    yield trial("long context", length=512)
    yield trial("unused suffix", [replace(buy, data=buy.data+bytes(range(127)))])
    yield trial("positive premium", fixture="fee premium above", price=1_010_000)
    yield trial("negative premium", [sell], fixture="fee premium below", price=990_000)
    yield trial("future mark", fixture="future observation")
    yield trial("close during wind down", fixture="wind down close")
    yield trial("close while stale", fixture="stale close")
    for slot in range(8):
        yield trial(f"existing position {slot}", fixture=f"reduce {slot}", amount=300)
        yield trial(f"close position {slot}", fixture=f"close {slot}")
    yield trial("inactive price", error=InstructionErrorCustom(106), fixture="stale")
    yield trial("resolved", error=DATA, fixture="resolved")
    yield trial("wind down open", error=InstructionErrorCustom(101), fixture="wind down open")
    yield trial("no initial margin", error=InstructionErrorCustom(107), fixture="one short on initial")
    yield trial("bad marker", error=DATA, marker=MAGIC+1)
    yield trial("bad status", error=DATA, marker=MAGIC+(7 << 32))
    yield trial("old nonce", error=DATA, mode=1, seq=7)
    yield trial("future nonce", error=DATA, mode=1)
    yield trial("zero price", error=DATA, price=0)
    yield trial("price too large", [order(limit=MAX)], DATA, price=10**12+1)
    yield trial("buyer limit", error=ARG, price=1_020_001)
    yield trial("seller limit", [sell], ARG, price=979_999)
    yield trial("nothing", error=DATA, amount=0)
    yield trial("overfill", error=DATA, amount=1001)
    yield trial("reduce through flat", [order(reduce=1)], ARG)
    yield trial("matcher rejects", error=InstructionErrorCustom(89), mode=2)
    yield trial("second price fails", [buy, order(limit=999999)], ARG)
    yield trial("third reduce fails", [sell, buy, order(reduce=1)], ARG)
    yield trial("second lacks margin", [buy, buy], InstructionErrorCustom(107), fixture="initial margin exact")
    yield trial("invalid order", [order(limit=0)], INPUT, invoked=0)
    yield trial("truncated", [replace(buy, data=buy.data[:-1])], INPUT, invoked=0)
    yield trial("maker has no matcher", error=ARG, chosen=Pubkey.default(), invoked=0)
    yield trial("wrong context", error=ARG, chosen=market, invoked=0)
    yield trial("wrong program", error=OWNER, context_owner=dex, invoked=0)
    yield trial("short context", error=DATA, length=143, invoked=0)
    yield trial("read only", [replace(buy, writable=(maker, taker, market))], DATA, invoked=0)
    yield trial("unsigned", [replace(buy, signed=())], InstructionErrorFieldless.MissingRequiredSignature, invoked=0)
    yield trial("same owner", error=ARG, changes=[(maker, 40, bytes(user))], invoked=0)
    yield trial("wrong taker", error=OWNER, changes=[(taker, 40, bytes(owner))], invoked=0)
    yield trial("wrong sysvar", [replace(buy, keys=keys[:6]+(owner, market))], ARG, invoked=0)
    yield trial("maker cache", error=DATA, fixture="wind down close", changes=[(maker, 208, 7)], invoked=0)
    yield trial("maker counter", error=DATA, fixture="wind down close", changes=[(maker, 192, 17)], invoked=0)
    yield trial("wrong market", error=DATA, fixture="wrong market DEX", invoked=0)


def many_cases(pid, program, user):
    dex, taker, market, owner, ctx = (Pubkey.new_unique() for _ in range(5))
    _, direct, _, state = next(trade_cases(dex, market, taker, user, owner, pid, RENT, SLOT))
    maker = direct[0].keys[2]
    portfolio = bytearray(state[maker].data)
    portfolio[72:104] = bytes(ctx)
    state[maker] = Account(RENT, bytes(portfolio), pid)
    sample = state.pop(market)
    markets = [Pubkey.new_unique() for _ in range(17)]

    def trial(name, n, active, sides=(0,), *, fail=None, partial=0, missing=0, invoked=None,
              narrow=False, quantity=100, stale=False):
        records = markets[:n]
        keys = (dex, taker, user, maker, program, ctx, IX, *records)
        before = dict(state)
        before[ctx] = Account(RENT, bytes(144)+pack("<QQ", partial, missing), program)
        for i, key in enumerate(records):
            row = bytearray(sample.data)
            pack_into("<Q", row, 8, i+1)
            if stale:
                pack_into("<Q", row, 288, SLOT-101)
            before[key] = Account(RENT, bytes(row), pid)
        calls = []
        for turn, side in enumerate(sides):
            data = bytearray([23])
            for i in range(n):
                buys = (i + side) % 2
                price = 1_000_000
                if narrow and turn == len(sides)-1 and i == n-1:
                    price += -1 if buys else 1
                data.extend(pack("<BBQQ", 0, buys, quantity if i in active else 0, price))
            calls.append(Call(bytes(data), keys, (user,), (maker, taker, ctx, *records)))
        err = TransactionErrorInstructionError(len(calls)-1, fail) if fail is not None else None
        return name, calls, err, before, len(calls) if invoked is None else invoked

    for n in range(2, 17):
        active = range(min(8, n))
        yield trial(f"paired {n}", n, active, (0, 1))
        yield trial(f"partial {n}", n, active, (1, 1, 0), partial=57)
    yield trial("empty request on 16", 16, ())
    yield trial("sparse eight", 16, range(1, 16, 2), (0, 1))
    yield trial("last only", 16, [15], (0, 0, 1))
    yield trial("missing quote", 8, range(8), missing=8, fail=DATA)
    yield trial("overfill at start", 8, range(8), partial=101, fail=DATA)
    yield trial("reject ninth", 9, range(9), fail=ARG, invoked=0)
    yield trial("limit on second pass", 8, range(8), (0, 1), narrow=True, fail=ARG)
    yield trial("all margin", 8, range(8), quantity=100_000, fail=InstructionErrorCustom(107))
    yield trial("all stale", 8, range(8), stale=True, fail=InstructionErrorCustom(106))


def send(vm, tx, before, name):
    for key, value in before.items():
        vm.set_account(key, value)
    payer = tx.message.account_keys[0]
    balance = vm.get_balance(payer)
    receipt = vm.send_transaction(tx)
    failed = isinstance(receipt, FailedTransactionMetadata)
    after = {key: vm.get_account(key) for key in before}
    if failed:
        assert before == after, (name, "rollback", [k for k in before if before[k] != after[k]])
    meta = receipt.meta() if failed else receipt
    keys = tx.message.account_keys
    calls = []
    for index, frame in enumerate(meta.inner_instructions()):
        for entry in frame:
            ix = entry.instruction()
            assert entry.stack_height() == 2, (name, entry)
            calls.append((index, keys[ix.program_id_index], tuple(keys[i] for i in ix.accounts), bytes(ix.data)))
    assert vm.get_balance(payer) == balance - meta.fee(), name
    logs = tuple(line for line in meta.logs() if line.startswith("Program log:"))
    return receipt.err() if failed else None, calls, after, meta.compute_units_consumed(), (
        meta.fee(), meta.return_data(), logs)


def measure(banks, tx, before, name, report):
    """Replay one signature in independent banks. CU is the sole cost difference."""
    lean, current, *control = [send(vm, tx, before, name) for vm in banks]
    if control:
        old, = control
        assert old[:3] == lean[:3] and old[4] == lean[4], (name, "baseline mismatch")
    report.setdefault("costs", []).append((name, lean[0] is not None, len(bytes(tx)),
                                           current[3], lean[3], old[3] if control else None))
    return lean, current


def check_matcher(lean_image, rootbit_image, *, bulk=False, baseline=None):
    if not __debug__:
        raise RuntimeError("assertions required")
    pid, program = Pubkey.new_unique(), Pubkey.new_unique()
    payer, user = Keypair(), Keypair()
    oracle = responder(bulk)
    banks = []
    for image in (lean_image, rootbit_image, baseline):
        if image is None:
            continue
        vm = LiteSVM().with_transaction_history(0)
        vm.warp_to_slot(SLOT)
        vm.airdrop(payer.pubkey(), 10**9)
        vm.add_program(pid, image)
        vm.add_program(program, oracle)
        banks.append(vm)
    report = dict(total=0, success=0, failed=0, cpis=0, lean_cu=0, rootbit_cu=0,
                  responder_sha256=sha256(oracle).hexdigest())
    scenarios = many_cases if bulk else cases
    for name, calls, expected, before, invoked in scenarios(pid, program, user.pubkey()):
        ixs = [Instruction(pid, call.data, [AccountMeta(k, k in call.signed, k in call.writable)
                                          for k in call.keys]) for call in calls]
        sign = [payer, user] if any(c.signed for c in calls) else [payer]
        tx = Transaction.new_signed_with_payer(ixs, payer.pubkey(), sign, banks[0].latest_blockhash())
        lean, rootbit = measure(banks, tx, before, name, report)
        assert lean[0] == rootbit[0] == expected, (name, lean[0], rootbit[0], expected)
        assert lean[1] == rootbit[1] and len(lean[1]) == invoked, (name, lean[1], rootbit[1], invoked)
        for index, target, accounts, payload in lean[1]:
            order = calls[index]
            maker, context = order.keys[3], order.keys[5]
            assert target == program and accounts == (context, maker, IX), (name, accounts)
            seq = (unpack_from("<Q", before[context].data, 8)[0] + index + 1) & MAX
            traded = sum(unpack_from("<Q", order.data, 3+18*j)[0] != 0 for j in range(len(order.keys)-7))
            assert len(payload) == 16 + 48*traded
            assert payload[:16] == pack("<QQ", 2+256*traded, seq)
        assert lean[2] == rootbit[2], (name, [k for k in before if lean[2][k] != rootbit[2][k]])
        assert lean[4] == rootbit[4], (name, lean[4], rootbit[4])
        report["total"] += 1
        report["cpis"] += invoked
        if expected is None:
            report["success"] += 1
            report["lean_cu"] += lean[3]
            report["rootbit_cu"] += rootbit[3]
        else:
            report["failed"] += 1
    return report
