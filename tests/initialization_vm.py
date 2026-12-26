"""Shared deterministic V16 account, transaction and rollback checks for LiteSVM."""
from check_v16 import (
    original, Account, LiteSVM, Meta, Instruction, Transaction, FailedTransactionMetadata,
    market, portfolio, user, vault, mint, token, owner, authority, program, payer, signer, system,
    spl, number,
)
from check_v16_extended import peer, other, peer_portfolio, peer_user, init_message
from solders.compute_budget import set_compute_unit_limit

N = 9419
PAYER = payer.pubkey()
LIMIT = 1_400_000


def address_data(n):
    return {
        PAYER: Account(10**10, b'', system),
        owner: Account(10**9, b'', system), other: Account(10**9, b'', system),
        mint: Account(10**9, bytes(36) + number(2_000_000_000, 8) + bytes([6, 1]) + bytes(36), spl),
        market: Account(10**9, bytes(1190 + 1797 * n), program),
        portfolio: Account(10**9, bytes(N), program),
        peer_portfolio: Account(10**9, bytes(N), program),
        user: Account(10**9, token(mint, owner, 10**9), spl),
        peer_user: Account(10**9, token(mint, other, 10**9), spl),
        vault: Account(10**9, token(mint, authority, 0), spl),
    }


def instruction(data, write, read=(), signed=(owner,)):
    return Instruction(program, data, [Meta(k, True, False) for k in signed]
                       + [Meta(k, False, True) for k in write]
                       + [Meta(k, False, False) for k in read])


def execute(elf, state, instructions, signers=(signer,), slot=0, limit=LIMIT, *, unix_ts=None):
    vm = LiteSVM()
    vm.warp_to_slot(slot)
    if unix_ts is not None:
        from solders.clock import Clock
        c = vm.get_clock()
        vm.set_clock(Clock(c.slot, c.epoch_start_timestamp, c.epoch, c.leader_schedule_epoch, unix_ts))
    vm.add_program(program, elf)
    for k, v in state.items():
        vm.set_account(k, v)
    tx = Transaction.new_signed_with_payer(
        [set_compute_unit_limit(limit), *instructions], PAYER, [payer, *signers], vm.latest_blockhash())
    result = vm.send_transaction(tx)
    failed = isinstance(result, FailedTransactionMetadata)
    info = result.meta() if failed else result
    current = {k: vm.get_account(k) for k in state}
    assert current[PAYER] == Account(state[PAYER].lamports - info.fee(), b'', system)
    if failed:
        assert current == {**state, PAYER: current[PAYER]}
    inner = [i.instruction() for group in info.inner_instructions() for i in group]
    return current, str(result.err()) if failed else None, bytes(tx), info.fee(), inner, info.compute_units_consumed()


def read(a, at):
    return int.from_bytes(a.data[at:at+8], 'little')


def patch(a, at, data):
    assert at + len(data) <= len(a.data)
    return Account(a.lamports, a.data[:at] + data + a.data[at + len(data):], a.owner)
