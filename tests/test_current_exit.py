"""Replay Exit.AlwaysCanClose on both complete programs in persistent LiteSVM banks.

Only the external wallets, quote mint and ordinary SPL accounts are seeded.
Core creates the DEX, vault and positionless portfolios. A separate fee payer
keeps the owner's SOL refund observable down to the last lamport.
"""
from hashlib import sha256
import json
from pathlib import Path
from struct import pack
import sys

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import create_account
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import InstructionErrorCustom, TransactionErrorInstructionError

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bounty_transfers import RENT, SLOT, TOKEN, trace
from cpi_receipts import reconcile
from current_core import CORE_DIGEST, CURRENT_COMPILER, TAGS, UPSTREAM
from market_model import updated, word

ALL = (1 << 64) - 1
CAPITAL = 100_000_000
SYSTEM = Pubkey.default()


def replay(images):
    # Disposable local keys. The donor never signs an exit.
    wallets = [Keypair.from_seed(bytes([i])*32) for i in range(141, 153)]
    payer, funder, owner, donor, dex, empty, paid, late, mint, dest, gift, pid = (
        w.pubkey() for w in wallets)
    vault, _ = Pubkey.find_program_address([b"dvlt", bytes(dex)], pid)
    watched = (funder, owner, donor, dex, empty, paid, late, mint, dest, gift, vault)
    issued = 2*CAPITAL + 1
    banks, rows = [], []
    for image in images:
        vm = LiteSVM()
        vm.warp_to_slot(SLOT)
        vm.airdrop(payer, 10**9)
        vm.airdrop(funder, 2*10**9)
        vm.add_program(pid, image)
        vm.set_account(mint, Account(RENT, bytes(36)+pack("<QBB", issued, 6, 1)+bytes(36), TOKEN))
        for key, user, balance in ((dest, owner, 2*CAPITAL), (gift, donor, 1)):
            vm.set_account(user, Account(RENT, b"", SYSTEM))
            data = pack("<32s32sQ", bytes(mint), bytes(user), balance)+bytes(36)+b"\1"+bytes(56)
            vm.set_account(key, Account(RENT, data, TOKEN))
        banks.append(vm)

    def allocate(key, length):
        return create_account(dict(from_pubkey=funder, to_pubkey=key, lamports=RENT, space=length, owner=pid))

    def call(data, keys, signed, writable):
        return Instruction(pid, data, [AccountMeta(k, k in signed, k in writable) for k in keys])

    def transfer(tag, p, signer, token, amount):
        return call(pack("<BQ", tag, amount), (dex, p, signer, token, mint, vault, TOKEN),
                    (signer,), (p, token, vault))

    def close(p):
        return call(bytes([19]), (p, owner), (owner,), (p, owner))

    def sign(*instructions):
        required = {a.pubkey for ix in instructions for a in ix.accounts if a.is_signer} | {payer}
        return Transaction.new_signed_with_payer(list(instructions), payer,
            [w for w in wallets if w.pubkey() in required], banks[0].latest_blockhash())

    def submit(name, tx, failure=None):
        expected_error = (TransactionErrorInstructionError(failure[0], InstructionErrorCustom(failure[1]))
                          if failure else None)
        results = []
        for vm in banks:
            before = {k: vm.get_account(k) for k in watched}
            balance = vm.get_balance(payer)
            receipt = vm.send_transaction(tx)
            failed = isinstance(receipt, FailedTransactionMetadata)
            error = receipt.err() if failed else None
            meta = receipt.meta() if failed else receipt
            after = {k: vm.get_account(k) for k in watched}
            assert error == expected_error, (name, error, expected_error, meta.logs())
            assert vm.get_balance(payer) == balance - meta.fee(), name
            if failed:
                assert after == before, (name, "rollback")
            cpis = trace(tx, meta)
            reconcile(before, after, cpis, token=TOKEN, mint=mint, failed=failed)
            events = [line for line in meta.logs() if line.startswith("Program log:")]
            results.append((before, after, events, cpis, error, meta.fee(), meta.return_data()))
        assert results[0] == results[1], name
        rows.append(dict(name=name, tx_sha256=sha256(bytes(tx)).hexdigest(), failure=failure))
        return results[0][:4]

    submit("init dex", sign(allocate(dex, 80), call(bytes([0, 0]), (dex, funder, mint, vault, TOKEN, SYSTEM),
                                                (dex, funder), (dex, funder, vault))))
    for name, p, capital in (("empty", empty, 0), ("funded", paid, CAPITAL), ("late", late, CAPITAL)):
        opening = [allocate(p, 904), call(bytes([5]), (dex, p, owner), (p, owner), (p,))]
        if capital:
            opening.append(transfer(6, p, owner, dest, capital))
        _, state, _, _ = submit("open "+name, sign(*opening))
        assert state[p].data == pack("<4sI32s32s32sQ", b"PFLO", 0, bytes(dex), bytes(owner),
                                    bytes(32), capital) + bytes(792)

    def exit_tx(p, amount, *extra):
        return sign(transfer(7, p, owner, dest, amount), close(p), *extra)

    def check_exit(name, tx, p, capital, failure=None):
        before, after, events, cpis = submit(name, tx, failure)
        assert word(before[p].data, 104) == capital and not any(before[p].data[112:]), name
        rows[-1].update(free=capital, closed=after[p] is None)
        if failure == (0, 103):
            assert not events and not cpis, name
            return
        amount = CAPITAL if failure == (1, 119) else capital
        # ALL on an empty account still performs a checked transfer of zero.
        assert cpis == [(0, TOKEN, (vault, mint, dest, vault), pack("<BQB", 12, amount, 6))], name
        expected = [f"Program log: 0x7, {amount:#x}, 0x0, 0x0, 0x0"]
        if failure != (1, 119):
            expected.append(f"Program log: 0x13, {SLOT:#x}, 0x0, 0x0, 0x0")
        assert events == expected, (name, events)
        if failure:
            return
        rent = before[p].lamports
        want = {**before, p: None}
        for key, delta in ((dest, capital), (vault, -capital), (owner, rent)):
            a = before[key]
            data = a.data if key == owner else updated(a.data, 64, word(a.data, 64)+delta)
            want[key] = Account(a.lamports + (delta if key == owner else 0), data,
                                a.owner, a.executable, a.rent_epoch)
        assert after == want, (name, "exit effects")
        rows[-1].update(received=capital, refund_lamports=rent)

    check_exit("literal zero on empty", exit_tx(empty, 0), empty, 0, (0, 103))
    check_exit("literal zero on funded", exit_tx(paid, 0), paid, CAPITAL, (0, 103))
    check_exit("all on empty", exit_tx(empty, ALL), empty, 0)
    # A third instruction fails on the still-funded second portfolio.
    check_exit("rollback after both calls", exit_tx(paid, ALL, close(late)), paid, CAPITAL, (2, 119))
    check_exit("all on funded", exit_tx(paid, ALL), paid, CAPITAL)

    # As in upstream core_money_tests.rs, both alternatives are fixed before
    # a stranger pays. Even the signatures predate the extra deposit here.
    fixed, all_free = exit_tx(late, CAPITAL), exit_tx(late, ALL)
    submit("stranger pays one", sign(transfer(6, late, donor, gift, 1)))
    check_exit("literal amount leaves one", fixed, late, CAPITAL+1, (1, 119))
    check_exit("all includes stranger payment", all_free, late, CAPITAL+1)
    for vm in banks:
        assert word(vm.get_account(dest).data, 64) == issued
        assert word(vm.get_account(vault).data, 64) == word(vm.get_account(gift).data, 64) == 0
        assert all(vm.get_account(p) is None for p in (empty, paid, late))
    return rows


def main(project, reference):
    if not __debug__:
        raise RuntimeError("assertions required")
    output = project/"current-exit.json"
    output.unlink(missing_ok=True)
    meta = json.loads((project/"build.json").read_bytes())
    image, lean = (project/"program.elf").read_bytes(), reference.read_bytes()
    assert meta["reference"] == UPSTREAM and meta["compiler"] == CURRENT_COMPILER
    assert meta["complete"] is True and meta["manual"] == [] and meta["generated"] == TAGS
    assert meta["elf_sha256"] == sha256(image).hexdigest() and image != lean
    assert len(lean) == 260608 and sha256(lean).hexdigest() == CORE_DIGEST
    rows = replay((image, lean))
    report = dict(reference=UPSTREAM, rootbit_sha256=meta["elf_sha256"], lean_sha256=CORE_DIGEST,
                  cases=rows, commits=sum(r["failure"] is None for r in rows),
                  rollbacks=sum(r["failure"] is not None for r in rows),
                  exits=sum(r.get("closed", False) for r in rows), formal_equivalence=False)
    output.write_text(json.dumps(report, indent=2)+"\n")
    print("ALL and close replay", report["exits"], "exits,", report["rollbacks"], "rollbacks")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
