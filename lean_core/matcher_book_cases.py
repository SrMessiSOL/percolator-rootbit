"""Differential matcher histories with marked losses, side cuts and liquidation."""

from dataclasses import replace
from struct import pack, pack_into, unpack_from

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_status import InstructionErrorCustom, TransactionErrorInstructionError

from liquidation_cases import liquidation_cases
from matcher_cases import ARG, DATA, IX, RENT, SLOT, many_cases, measure, responder
from position_cases import leg


def scenarios(pid, program, user):
    seed = {name: (calls[0], state) for name, calls, _, state, _ in many_cases(pid, program, user)}
    base = 2**62

    def trial(name, count, *, long=1000, short=1000, raw=1000, pending=0,
              gain=0, pool=0, fee=0, turns=(0,), capital=10000, lending=0,
              invalid=False, fail=None, borrower=None, stale=False, reduce=False):
        call, seed_state = seed[f"paired {max(count, 2)}"]
        dex, taker, _, maker, _, context, _, *books = call.keys
        books = books[:count]
        state = dict(seed_state)
        a, b = bytearray(state[maker].data), bytearray(state[taker].data)
        sums = [[0, 0], [0, 0]]
        for i, key in enumerate(books):
            market = bytearray(state[key].data)
            pack_into("<H", market, 6, lending)
            pack_into("<Q", market, 232, fee)
            if stale:
                pack_into("<Q", market, 288, SLOT-101)
            pack_into("<9Q", market, 320, long, short, 1000, 1000, 2, pool, 500, 2*gain, 0)
            for side_no, data in enumerate((a, b)):
                side = 1 + ((i + side_no + 1) % 2)
                contracts = long if side == 1 else short
                exposure = (raw*contracts + 999)//1000
                extra = int(contracts != 1000 and exposure != 0)
                mm, im = [(exposure*rate + 9999)//10000 + extra for rate in (80, 380)]
                if side_no == 0 and invalid and i == count-1:
                    mm += 1
                sums[side_no][0] += mm
                sums[side_no][1] += im
                slot = i if side_no == 0 else 7-i
                delta = pending if isinstance(pending, int) else pending[i % len(pending)]
                entry = base + (delta if side_no else 0)
                at = 136 + 96*slot
                data[at:at+96] = leg(key, side, raw, gain, mm, im, mm, entry, i+1)
            state[key] = Account(RENT, bytes(market), pid)
        for key, data, (mm, im) in zip((maker, taker), (a, b), sums, strict=True):
            pack_into("<4Q", data, 104, capital if key == taker else 10000, mm, mm, im)
            state[key] = Account(RENT, bytes(data), pid)
        calls = []
        if borrower:
            # The first instruction changes interest, pools and raw units.
            # A fresh pair trades against that same market in the same tx.
            victim = Pubkey.new_unique()
            samples = liquidation_cases(dex, books[0], victim, user, context, pid, RENT, SLOT)
            _, ix, _, initial = next(s for s in samples if s[0] == "liquidate " + borrower)
            calls.extend(ix)
            state.update(initial)
            market = bytearray(state[books[0]].data)
            pack_into("<Q", market, 248, 10**13)
            state[books[0]] = Account(RENT, bytes(market), pid)
            state[taker], state[maker] = seed_state[taker], seed_state[maker]
        for turn in turns:
            raw_order = b"".join(pack("<BBQQ", int(reduce), (i+turn) % 2, 100, 1_000_000)
                                 for i in range(count))
            calls.append(replace(call, keys=call.keys[:7+count], data=b"\x17"+raw_order))
        err = TransactionErrorInstructionError(len(calls)-1, fail) if fail is not None else None
        return name, state, calls, err, 0 if invalid else len(turns)

    debt = 10**9
    margin = InstructionErrorCustom(107)
    for n in (1, 2, 8):
        for side in (0, 1):
            label = f"{n} markets, {'buy' if side else 'sell'} first"
            turns = (side, 1-side)
            yield trial("fees "+label, n, turns=turns, fee=20)
            yield trial("pending loss "+label, n, turns=turns, pending=debt, fee=10)
            yield trial("pending gain "+label, n, turns=turns, pending=-debt, pool=110)
            yield trial("partial credit "+label, n, turns=turns, pending=-debt, pool=20)
            yield trial("credit from insurance "+label, n, turns=turns, gain=11, lending=5000)
            yield trial("cut "+label, n, turns=turns, long=801, short=903, raw=733, fee=20)
            yield trial("cut and debt "+label, n, turns=turns, long=999, short=888, pending=(debt, -debt))
        yield trial(f"invalid maker {n}", n, long=999, invalid=True, fail=DATA)
        yield trial(f"debt exceeds cash {n}", n, pending=debt, capital=1, fail=margin)
        yield trial(f"reduce blocked {n}", n, turns=(1,), reduce=True, fail=ARG)
        yield trial(f"reduce allowed {n}", n, turns=(0,), reduce=True)
    yield trial("liquidate then sell", 1, borrower="prior cut")
    yield trial("liquidate then buy", 1, borrower="prior cut", turns=(1,))
    yield trial("rollback liquidation", 1, borrower="prior cut", reduce=True, fail=ARG)


def check_book(lean_image, rootbit_image, *, baseline=None):
    if not __debug__:
        raise RuntimeError("assertions required")
    pid, program = Pubkey.new_unique(), Pubkey.new_unique()
    payer, user = Keypair(), Keypair()
    oracle = responder(True)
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
    report = dict(total=0, success=0, failed=0, cpis=0, lean_cu=0, rootbit_cu=0)
    for name, before, calls, expected, invoked in scenarios(pid, program, user.pubkey()):
        ixs = [Instruction(pid, c.data, [AccountMeta(k, k in c.signed, k in c.writable)
                                         for k in c.keys]) for c in calls]
        tx = Transaction.new_signed_with_payer(ixs, payer.pubkey(), [payer, user], banks[0].latest_blockhash())
        lean, rootbit = measure(banks, tx, before, name, report)
        assert lean[0] == rootbit[0] == expected, (name, lean[0], rootbit[0], expected)
        assert lean[1] == rootbit[1] and len(lean[1]) == invoked, (name, lean[1], rootbit[1], invoked)
        for nonce, (index, target, accounts, payload) in enumerate(lean[1], 1):
            call = calls[index]
            maker, context = call.keys[3], call.keys[5]
            count = len(call.keys) - 7
            assert target == program and accounts == (context, maker, IX)
            assert len(payload) == 16 + 48*count
            assert unpack_from("<QQ", payload) == (2 + 256*count, nonce)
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
