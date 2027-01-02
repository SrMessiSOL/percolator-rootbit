"""Core/Audit/CloseThin.lean, NoFreeRide: refresh then liquidate in one slot.

Start at a seeded position. Execute an actual Op 6 token transfer, then fork
the committed accounts for each signed transaction. Only the fee payer signs
the follow-ups. The Op 27 extension is separate from the two-call promise.
"""
from hashlib import sha256
import json
from pathlib import Path
from struct import pack_into
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_candidate_thin as thin
import test_bounty_transfers as spl
from check import (Account, AccountMeta, FailedTransactionMetadata, Instruction,
                   InstructionErrorCustom, LiteSVM, SLOT, Transaction, TransactionErrorInstructionError)
from market_model import word
from oracle import Call, expected

PID, DEX, PFL, MARKET, TAKER = spl.PROGRAM, spl.DEX, spl.PORTFOLIO, thin.FIRST, spl.BENEFICIARY
LOCK, LIMIT, MARGIN = 4_000_000, 4_520_000, 45_200_000
KEYS = (DEX, PFL, MARKET)


def fund(image, amount):
    case = spl.Case("top up", ((6, amount),), outside=50*thin.U, vault=LOCK, flag=0)
    seed = spl.initial(case)
    records, _ = thin.fixture((thin.Position(LOCK, True),))
    # Use the SPL fixture's DEX and authorities with the seeded $904 position.
    p = seed[PFL].data[:104] + records[thin.PFL].data[104:]
    m = records[MARKET].data
    seed[PFL] = Account(spl.RENT, p, PID)
    seed[MARKET] = Account(spl.RENT, m[:16]+bytes(DEX)+m[48:], PID)
    bank = LiteSVM()
    bank.warp_to_slot(SLOT)
    bank.add_program(PID, image)
    payer = spl.PAYER.pubkey()
    bank.airdrop(payer, 10**9)
    for key, account in seed.items():
        bank.set_account(key, account)
    before = {k: bank.get_account(k) for k in seed}
    call = spl.transfer(6, amount)
    ix = Instruction(PID, call.data, [AccountMeta(k, k in call.signed, k in call.writable) for k in call.keys])
    tx = Transaction.new_signed_with_payer([ix], payer, [spl.PAYER, spl.FUNDER], bank.latest_blockhash())
    receipt = bank.send_transaction(tx)
    assert not isinstance(receipt, FailedTransactionMetadata), (amount, receipt)
    after = {k: bank.get_account(k) for k in seed}
    post, logs, transfers = spl.transition(case, [call], before)
    assert after == post and spl.trace(tx, receipt) == transfers and len(transfers) == 1
    assert [s for s in receipt.logs() if s.startswith("Program log:")] == logs
    assert bank.get_balance(payer) == 10**9-receipt.fee()
    assert word(after[PFL].data, 104) == amount and word(after[spl.VAULT].data, 64) == LOCK+amount
    return after, sha256(bytes(tx)).hexdigest(), receipt.fee(), receipt.return_data()


def replay(images, amount):
    a, b = [fund(image, amount) for image in images]
    assert a == b, (amount, "deposit")
    start, deposit_hash, deposit_fee, _ = a
    # Independently derive the refresh from the unchanged Op 10 reference.
    refresh = Call(bytes([10]), KEYS, (), KEYS[1:])
    failure, refreshed, _, _ = expected([refresh], start, PID, SLOT)
    assert failure is None
    locked = min(LOCK+amount, MARGIN)
    free = LOCK+amount-locked
    p = refreshed[PFL].data
    assert word(p, 104) == free and word(p, 112) == word(p, 136+7*96+88) == locked
    assert word(p, 120) == MARGIN and not any(p[4:8]) and refreshed[MARKET] == start[MARKET]
    closed = locked < LIMIT
    metas = [AccountMeta(k, False, k != DEX) for k in KEYS]
    ops = {tag: Instruction(PID, bytes([tag]), metas) for tag in (10, 12)}
    ops[27] = Instruction(PID, bytes([27]), [AccountMeta(k, False, True) for k in (PFL, TAKER)])
    history = []
    # Op 12 alone must reject the free top-up. A refresh that fills the
    # entire maintenance lock and leaves change also prevents liquidation.
    for tags in ((12,), (10,), (10, 12), (10, 12, 27)):
        calls = [ops[t] for t in tags]
        rows = [thin.execute(PID, image, thin.PAYER, start, calls) for image in images]
        error, after, fee, _, logs, tx = rows[0]
        assert rows[0] == rows[1], (amount, tags, error, rows[1][0])
        reject = None
        if tags == (12,):
            reject = (0, 116)
        elif 12 in tags and free:
            reject = (1, 116)
        elif 27 in tags and not closed:
            reject = (2, 119)
        wanted = TransactionErrorInstructionError(reject[0], InstructionErrorCustom(reject[1])) if reject else None
        assert error == wanted, (amount, tags, error, wanted)
        history.append(dict(ops=tags, rejection=reject, fee=fee, tx_sha256=sha256(tx).hexdigest()))
        if reject:
            # execute checks rollback of the whole attempted batch.
            assert after == start
        elif tags == (10,) or not closed:
            assert after == refreshed, (amount, tags, "preserve position")
        else:
            market = bytearray(start[MARKET].data)
            pack_into("<5Q", market, 320, 10*thin.U, 10*thin.U, 10*thin.U, 20*thin.U, 2)
            pack_into("<Q", market, 392, locked)
            assert after[MARKET].data == market and after[MARKET].lamports == spl.RENT
            assert all(after[k] == start[k] for k in start if k not in (PFL, MARKET, TAKER))
            if 27 in tags:
                assert after[PFL] is None and after[TAKER].lamports == 2*spl.RENT
                assert logs[-1].startswith("Program log: 0x1b, ")
            else:
                assert after[PFL].data == b"PFLO" + bytes([1, 0, 0, 0]) + p[8:104] + bytes(800)
                assert after[PFL].lamports == spl.RENT and after[TAKER] == start[TAKER]
    return dict(amount=amount, deposit_sha256=deposit_hash, deposit_fee=deposit_fee,
                locked=locked, free=free, liquidated=closed, comparisons=history)


def main(program, reference):
    if not __debug__:
        raise RuntimeError("assertions required")
    image, lean = program.read_bytes(), reference.read_bytes()
    assert SLOT == spl.SLOT and len(lean) == 260200 and sha256(lean).hexdigest() == thin.LEAN and image != lean
    rows = [replay((image, lean), n) for n in (1, 519_999, 520_000, 41_200_001)]
    assert [r["liquidated"] for r in rows] == [True, True, False, False]
    report = dict(rootbit_sha256=sha256(image).hexdigest(), lean_sha256=thin.LEAN,
                  synthetic_initial_states=True, formal_equivalence=False, cases=rows)
    (program.parent/"thin-rescue.json").write_text(json.dumps(report, indent=2)+"\n")
    print("Top-up replay: 4 SPL deposits, 16 same-slot follow-up comparisons")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
