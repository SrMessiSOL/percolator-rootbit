"""Verify exact-capacity V16 deployments in isolated LiteSVMs via loader-v3."""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack

from solders import system_program as system
from solders.instruction import AccountMeta as Meta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.sysvar import CLOCK, RENT
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import InstructionErrorFieldless, TransactionErrorInstructionError

LOADER = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
# One authority/payer signature, three keys, one Write. Check the wire size below.
CHUNK = 1012


def deploy(path):
    if not __debug__:
        raise RuntimeError("Deployment checks require Python assertions")
    elf = path.read_bytes()
    vm = LiteSVM()
    assert vm.get_sigverify() and vm.get_account(LOADER).executable
    payer, buffer, program = Keypair(), Keypair(), Keypair()
    wallet, buf, pid = payer.pubkey(), buffer.pubkey(), program.pubkey()
    data = Pubkey.find_program_address([bytes(pid)], LOADER)[0]
    rent = vm.minimum_balance_for_rent_exemption
    initial = 200_000_000_000
    vm.airdrop(wallet, initial)
    assert vm.get_balance(wallet) == initial

    def allocate(address, size):
        return system.create_account(system.CreateAccountParams(
            from_pubkey=wallet, to_pubkey=address, lamports=rent(size), space=size, owner=LOADER))

    def send(instructions, signer=None):
        signers = [payer] if signer is None else [payer, signer]
        tx = Transaction.new_signed_with_payer(
            instructions, wallet, signers, vm.latest_blockhash())
        assert len(bytes(tx)) <= 1232
        return vm.send_transaction(tx)

    def submit(*instructions, signer=None):
        result = send(instructions, signer)
        if isinstance(result, FailedTransactionMetadata):
            raise AssertionError((result.err(), result.meta().logs()))
        return result.fee()

    def verify(address, expected, executable=False):
        account = vm.get_account(address)
        assert account.owner == LOADER and account.executable == executable
        assert account.data == expected and account.lamports == rent(len(expected))
        return account.lamports

    # InitializeBuffer followed by Write transactions. No direct VM account edits.
    authority = Meta(wallet, True, False)
    writable_buffer = Meta(buf, False, True)
    init = Instruction(LOADER, pack("<I", 0), [writable_buffer, Meta(wallet, False, False)])
    fees = submit(allocate(buf, 37 + len(elf)), init, signer=buffer)
    offsets = range(0, len(elf), CHUNK)
    for offset in offsets:
        chunk = elf[offset:offset + CHUNK]
        payload = pack("<IIQ", 1, offset, len(chunk)) + chunk
        fees += submit(Instruction(LOADER, payload, [writable_buffer, authority]))
    temporary = verify(buf, pack("<IB", 1, 1) + bytes(wallet) + elf)
    assert initial - vm.get_balance(wallet) == temporary + fees

    # DeployWithMaxDataLen takes the payload length without the 45-byte header.
    deploy_ix = Instruction(LOADER, pack("<IQ", 2, len(elf)), [
        Meta(wallet, True, True), Meta(data, False, True), Meta(pid, False, True),
        writable_buffer, Meta(RENT, False, False), Meta(CLOCK, False, False),
        Meta(system.ID, False, False), authority])
    fees += submit(allocate(pid, 36), deploy_ix, signer=program)
    slot = vm.get_clock().slot
    program_rent = verify(pid, pack("<I", 2) + bytes(data), True)
    data_rent = verify(data, pack("<IQB", 3, slot, 1) + bytes(wallet) + elf)
    assert vm.get_account(buf) is None
    debit = initial - vm.get_balance(wallet)
    assert debit == program_rent + data_rent + fees

    # Confirm that V16 actually handles the unknown tag after activation.
    vm.warp_to_slot(slot + 1)
    result = send([Instruction(pid, b"\xff", [])])
    assert isinstance(result, FailedTransactionMetadata)
    assert result.err() == TransactionErrorInstructionError(
        0, InstructionErrorFieldless.InvalidInstructionData)
    assert f"Program {pid} invoke [1]" in result.meta().logs()
    print(f"{path.name} sha256={sha256(elf).hexdigest()} bytes={len(elf)} "
          f"writes={len(offsets)} transactions={len(offsets) + 2} "
          f"lamports: buffer={temporary} program={program_rent} programdata={data_rent} "
          f"rent={program_rent + data_rent} fees={fees} debit={debit}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", nargs="+", type=Path)
    for path in parser.parse_args().elf:
        deploy(path)
