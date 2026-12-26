"""A theater operator copies a lighting cue between two nonadjacent fixtures.

One program must handle boards of different lengths. The 12-byte header
contains the venue and revision. The rest holds packed 11-byte fixtures.
Both selected slots must be present, active and distinct. The destination
channel must match the request. Success copies the source cue and intensity
and increments the global revision once. Keep the destination channel, source,
all other fixtures and the separate policy account byte-for-byte intact.

Reject incomplete records, invalid indices, unauthorized writes, stale
channels and revision overflow. A late intensity refusal must also undo a
previous successful instruction in the same transaction. Check both success
and rejection against independently assembled account images in LiteSVM.
"""

from hashlib import sha256
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from toolchain import use_rootbit

use_rootbit()
from rb.dispatch import bundle
from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata


LIGHTS = """program lights
checked integers
record Fixture channel:u16 cue:u64 intensity:u8
input tag:u8 origin:u64 destination:u64 channel:u16
account operator signer
account board mut owned prefix venue:u32 revision:u64
account policy owned venue:u32 ceiling:u8 director:pubkey
require policy.director == operator.key else 40
require board.venue == policy.venue else 41
require origin != destination else 42
view source = tail(board)[origin] as Fixture
    require source.channel != 0 else 43
    let cue:u64 = source.cue
    let level:u8 = source.intensity
endview
view mut target = tail(board)[destination] as Fixture
    require target.channel != 0 else 43
    require target.channel == channel else 44
    target.cue = cue
    target.intensity = level
endview
board.revision = board.revision + 1
require level <= policy.ceiling else 45
accept
"""

HEADER = struct.Struct("<IQ")
FIXTURE = struct.Struct("<HQB")
MAX = 2**64 - 1
VENUE = 157
TAG = 17


def board_data(count, revision=9):
    # Inactive slots retain dirty payloads. Index 4 carries an over-limit cue.
    records = [FIXTURE.pack(0 if i == 2 else i + 100, MAX - 13 * i,
                            241 if i == 4 else i % 191) for i in range(count)]
    return HEADER.pack(VENUE, revision) + b"".join(records)


def expected(before, operations):
    """Apply successful copies directly to bytes, independently of the compiler."""
    data = bytearray(before)
    for src, dst, _ in operations:
        start, target = 12 + 11 * src, 12 + 11 * dst
        data[target + 2:target + 11] = data[start + 2:start + 11]
        revision = int.from_bytes(data[4:12], "little")
        data[4:12] = (revision + 1).to_bytes(8, "little")
    return bytes(data)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    elf = bundle([(TAG, LIGHTS)], outline=True, decode_first=True)
    program, board, policy = (Pubkey.new_unique() for _ in range(3))
    payer, operator = Keypair(), Keypair()
    commits = rejects = 0

    def run(name, before, operations, *, error=None, signed=True, writable=True,
            foreign=False, authorized=True):
        nonlocal commits, rejects
        vm = LiteSVM()
        vm.add_program(program, elf)
        vm.airdrop(payer.pubkey(), 10**9)
        owner = Pubkey.new_unique() if foreign else program
        director = operator.pubkey() if authorized else Pubkey.new_unique()
        guard = Account(10**9, struct.pack("<IB", VENUE, 190) + bytes(director), program)
        vm.set_account(board, Account(10**9, before, owner))
        vm.set_account(policy, guard)
        metas = [AccountMeta(operator.pubkey(), signed, False),
                 AccountMeta(board, False, writable), AccountMeta(policy, False, False)]
        instructions = [Instruction(program, struct.pack("<BQQH", TAG, *op), metas)
                        for op in operations]
        tx = Transaction.new_signed_with_payer(instructions, payer.pubkey(),
                                              [payer, operator] if signed else [payer],
                                              vm.latest_blockhash())
        result = vm.send_transaction(tx)
        failed = isinstance(result, FailedTransactionMetadata)
        assert failed == (error is not None), (name, result)
        if failed:
            message = str(result.err())
            assert f"(({len(operations) - 1}," in message, (name, message)
            assert f"Custom({error})" in message, (name, message)
            after = before
            rejects += 1
        else:
            after = expected(before, operations)
            commits += 1
        assert vm.get_account(board) == Account(10**9, after, owner), name
        assert vm.get_account(policy) == guard, name
        assert not any((result.meta() if failed else result).inner_instructions()), name

    for count in (7, 19, 6001):
        data = board_data(count)
        last = count - 1
        first = (1, last, last + 100)
        run("forward", data, [first])
        run("reverse", data, [(last, 0, 100)])
        run("read just-written slot", data, [first, (last, 3, 103)])
        run("late failure", data, [(4, last, last + 100)], error=45)
        run("undo both writes", data, [first, (4, 3, 103)], error=45)
        run("partial record", data + b"x", [first], error=13)
        run("missing source", data, [(count, 3, 103)], error=13)
        run("missing destination", data, [(1, count, 100)], error=13)

    data = board_data(7)
    action = [(1, 6, 106)]
    run("short header", data[:11], action, error=6)
    run("wrong venue", HEADER.pack(VENUE + 1, 9) + data[12:], action, error=41)
    run("no records", data[:12], action, error=13)
    run("wide source", data, [(2**32 + 1, 6, 106)], error=13)
    run("wide destination", data, [(1, MAX, 106)], error=13)
    run("same slot", data, [(1, 1, 101)], error=42)
    run("inactive source", data, [(2, 6, 106)], error=43)
    run("inactive destination", data, [(1, 2, 0)], error=43)
    run("stale channel", data, [(1, 6, 101)], error=44)
    run("overflow after copy", board_data(7, MAX), action, error=11)
    run("wrong operator", data, action, authorized=False, error=40)
    run("missing signature", data, action, signed=False, error=3)
    run("read-only board", data, action, writable=False, error=4)
    run("foreign board", data, action, foreign=True, error=9)
    assert (commits, rejects) == (9, 29)
    print(f"Lighting controls passed with {commits} commits, {rejects} rollbacks, "
          f"{len(elf)} bytes, SHA256 {sha256(elf).hexdigest()}")


if __name__ == "__main__":
    main()
