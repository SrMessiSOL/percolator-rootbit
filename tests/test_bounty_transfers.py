"""Replay collateral header resets and SPL rollback against both 24-operation ELFs.

Seeded, isolated LiteSVM fixtures exercise the byte-level contract. Noncanonical
flag values and underfunded vaults are synthetic robustness cases. This does
not establish that a successful protocol history can create those states.
"""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from struct import pack, unpack_from
import sys

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.token import ID as TOKEN
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import InstructionErrorCustom, TransactionErrorInstructionError

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"lean_core"))
from cpi_receipts import reconcile
from oracle import Call, expected

LEAN = "4bb51399a2b554d185b2802cb9fbe683bf9bbc5d86d276ca96e814b7717ffdf8"
SLOT, RENT = 500_000_000, 10**8
# Public deterministic local fixtures only. Neither the fee payer nor
# the beneficiary is the portfolio owner or the external token authority.
PAYER, OWNER, FUNDER = [Keypair.from_seed(bytes([n])*32) for n in range(71, 74)]
PROGRAM, DEX, PORTFOLIO, MINT, EXTERNAL, BENEFICIARY = [
    Pubkey.from_bytes(bytes([n])*32) for n in range(74, 80)]
VAULT, BUMP = Pubkey.find_program_address([b"dvlt", bytes(DEX)], PROGRAM)


@dataclass(frozen=True)
class Case:
    name: str
    transfers: tuple
    capital: int = 0
    outside: int = 20
    vault: int = 20
    flag: int = 1
    close: bool = False
    failure: tuple | None = None
    cpis: int = 1


def cases():
    for flag in (1, 0x01000001, 0xFFFFFFFF):
        yield Case(f"deposit clears {flag:#x}", ((6,10),), flag=flag)
        yield Case(f"withdraw clears {flag:#x}", ((7,10),), capital=10, flag=flag)
    yield Case("deposit then withdraw", ((6,10),(7,10)), cpis=2)
    yield Case("withdraw then deposit", ((7,10),(6,10)), capital=10, cpis=2)
    yield Case("zero deposit", ((6,0),), failure=(0,103), cpis=0)
    yield Case("insufficient free capital", ((7,11),), capital=10, failure=(0,108), cpis=0)
    yield Case("deposit SPL failure", ((6,10),), outside=9, failure=(0,1))
    yield Case("withdraw SPL failure", ((7,10),), capital=10, vault=9, failure=(0,1))
    yield Case("second deposit SPL failure", ((6,4),(6,7)), outside=10, failure=(1,1), cpis=2)
    yield Case("second withdraw SPL failure", ((7,4),(7,7)), capital=11, vault=10, failure=(1,1), cpis=2)
    # In these last cases the four balances and all leg occupancy bytes
    # are zero at close. The flag is the sole discriminator. The payment
    # succeeds in the control and fails after either reset, rolling back
    # already successful SPL transfers and the portfolio header together.
    yield Case("empty marked portfolio closes", (), close=True, cpis=0)
    yield Case("withdraw cancels bounty", ((7,10),), capital=10, close=True, failure=(1,119))
    yield Case("round trip cancels bounty", ((6,10),(7,10)), close=True, failure=(2,119), cpis=2)


def initial(case):
    def token(authority, amount):
        raw = pack("<32s32sQ", bytes(MINT), bytes(authority), amount) + bytes(36) + b"\1" + bytes(56)
        return Account(RENT, raw, TOKEN)

    dex = pack("<4s4B32s32sQ", b"PDEX", BUMP, 6, 0, 0, bytes(MINT), bytes(VAULT), 1)
    header = pack("<4sI32s32s32s4Q", b"PFLO", case.flag, bytes(DEX), bytes(OWNER.pubkey()),
                  bytes(range(32)), case.capital, 0, 0, 0)
    # Nonzero bytes in inactive records detect accidental tail changes.
    legs = b"".join(b"\0\0" + bytes([i+1])*94 for i in range(8))
    mint = bytes(36) + pack("<QBB", case.outside + case.vault, 6, 1) + bytes(36)
    return {
        DEX: Account(RENT, dex, PROGRAM), PORTFOLIO: Account(RENT, header+legs, PROGRAM),
        OWNER.pubkey(): Account(RENT, b"", Pubkey.default()),
        FUNDER.pubkey(): Account(RENT, b"", Pubkey.default()),
        BENEFICIARY: Account(RENT, b"", Pubkey.default()),
        EXTERNAL: token(FUNDER.pubkey(), case.outside), VAULT: token(VAULT, case.vault),
        MINT: Account(RENT, mint, TOKEN),
    }


def transfer(tag, amount):
    signer = FUNDER.pubkey() if tag == 6 else OWNER.pubkey()
    roles = DEX, PORTFOLIO, signer, EXTERNAL, MINT, VAULT, TOKEN
    return Call(pack("<BQ", tag, amount), roles, (signer,), (PORTFOLIO, EXTERNAL, VAULT))


def transition(case, calls, before):
    # Reuse the independent collateral and SPL model for unchanged fields.
    # The new header write clears the complete u32 after either transfer.
    failure, post, events, receipts = expected(calls, before, PROGRAM, SLOT)
    assert len(receipts) == case.cpis, case.name
    if failure is None and calls:
        old = post[PORTFOLIO]
        raw = old.data[:4] + bytes(4) + old.data[8:]
        post[PORTFOLIO] = Account(old.lamports, raw, old.owner, old.executable, old.rent_epoch)
    if case.close:
        assert failure is None
        data = post[PORTFOLIO].data
        assert not any(data[104:136]) and not any(data[136::96])
        if unpack_from("<I", data, 4)[0] == 1:
            recipient = post[BENEFICIARY]
            post[BENEFICIARY] = Account(recipient.lamports + post[PORTFOLIO].lamports,
                                        recipient.data, recipient.owner, recipient.executable, recipient.rent_epoch)
            post[PORTFOLIO] = None
            events.append(f"Program log: 0x1b, {SLOT:#x}, 0x0, 0x0, 0x0")
        else:
            failure = len(calls)
            post = before
    assert failure == (case.failure[0] if case.failure else None), case.name
    return post, events, receipts


def trace(tx, meta):
    keys = tx.message.account_keys
    result = []
    for outer, inner in enumerate(meta.inner_instructions()):
        for entry in inner:
            assert entry.stack_height() == 2
            ix = entry.instruction()
            result.append((outer, keys[ix.program_id_index], tuple(keys[i] for i in ix.accounts), bytes(ix.data)))
    return result


def compare(case, binaries):
    seed = initial(case)
    calls = [transfer(*pair) for pair in case.transfers]
    instructions = [Instruction(PROGRAM, c.data, [AccountMeta(k, k in c.signed, k in c.writable)
                                                  for k in c.keys]) for c in calls]
    if case.close:
        instructions.append(Instruction(PROGRAM, bytes([27]), [AccountMeta(k, False, True)
                                                                for k in (PORTFOLIO, BENEFICIARY)]))
    signed = {k for c in calls for k in c.signed}
    wallets = [PAYER] + [w for w in (OWNER, FUNDER) if w.pubkey() in signed]
    tx, rows = None, []
    for image in binaries:
        bank = LiteSVM()
        bank.warp_to_slot(SLOT)
        bank.add_program(PROGRAM, image)
        bank.airdrop(PAYER.pubkey(), 10**9)
        for key, account in seed.items():
            bank.set_account(key, account)
        before = {k:bank.get_account(k) for k in seed}
        if tx is None:
            tx = Transaction.new_signed_with_payer(instructions, PAYER.pubkey(), wallets, bank.latest_blockhash())
        result = bank.send_transaction(tx)
        failed = isinstance(result, FailedTransactionMetadata)
        status = result.err() if failed else None
        error = TransactionErrorInstructionError(case.failure[0], InstructionErrorCustom(case.failure[1])) if case.failure else None
        assert status == error, (case.name, status, error)
        meta = result.meta() if failed else result
        after = {k:bank.get_account(k) for k in seed}
        post, events, receipts = transition(case, calls, before)
        actual = trace(tx, meta)
        logs = [s for s in meta.logs() if s.startswith("Program log:")]
        assert logs == events and actual == receipts, (case.name, logs, events, actual, receipts)
        assert after == post, (case.name, [str(k) for k in seed if after[k]!=post[k]])
        assert bank.get_balance(PAYER.pubkey()) == 10**9 - meta.fee(), case.name
        reconcile(before, after, actual, token=TOKEN, mint=MINT, failed=failed)
        if failed:
            assert after == before, case.name
        elif calls:
            assert after[PORTFOLIO].data[:8] == b"PFLO" + bytes(4)
        rows.append((before, after, status, meta.fee(), meta.return_data(), logs, actual, meta.compute_units_consumed()))
    assert rows[0][:-1] == rows[1][:-1], case.name
    return dict(name=case.name, initial_flag=case.flag, transfers=case.transfers, close=case.close,
                failure=case.failure, inner_transfers=case.cpis, fee=rows[0][3],
                tx_sha256=sha256(bytes(tx)).hexdigest(), rootbit_cu=rows[0][-1], lean_cu=rows[1][-1])


def main(program, reference):
    if not __debug__:
        raise RuntimeError("assertions required")
    image, lean = program.read_bytes(), reference.read_bytes()
    assert len(lean)==260200 and sha256(lean).hexdigest()==LEAN and image!=lean
    dest = program.parent/"bounty-transfers.json"
    dest.unlink(missing_ok=True)
    rows = [compare(case, (image,lean)) for case in cases()]
    report = dict(rootbit_sha256=sha256(image).hexdigest(), lean_sha256=LEAN, cases=rows,
                  commits=sum(r["failure"] is None for r in rows),
                  rollbacks=sum(r["failure"] is not None for r in rows),
                  inner_transfers=sum(r["inner_transfers"] for r in rows),
                  synthetic_initial_states=True, formal_equivalence=False)
    dest.write_text(json.dumps(report,indent=2)+"\n")
    print("Collateral flag replay", report["commits"], "commits,", report["rollbacks"],
          "rollbacks,", report["inner_transfers"], "SPL transfer attempts")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
