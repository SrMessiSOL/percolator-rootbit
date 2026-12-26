"""Lighting board contract for changing, releasing and reusing sparse fixtures.

Each instruction supplies a channel, cue, direction and nonzero adjustment.
A board has a venue, revision, occupancy bitmap and 1..64 packed fixtures.
Bit i denotes the physical record at index i. Increasing an existing channel
keeps its slot even when an earlier hole exists. An unseen channel takes
the lowest free index. Decreasing to zero clears the entire record and its
bit. No other fixture moves. A commit increments the global revision once.

Require the signed operator and linked venue, complete records, consistent
bitmap, empty unused bytes, and a single match for the requested channel.
Reject stale cues, excessive reductions, exhausted capacity and overflow.
A late policy rejection restores all prior writes, including earlier
instructions in the same transaction. Rebuild every expected byte from a
Python list of optional fixtures and compare against one local LiteSVM ELF.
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


LIGHTS = """program dimmer
checked integers
record Fixture channel:u16 cue:u64 intensity:u8
input tag:u8 channel:u16 cue:u64 raise_level:u8 amount:u8
account operator signer
account board mut owned prefix venue:u32 revision:u64 bitmap:u64
account policy owned venue:u32 ceiling:u8 director:pubkey
require policy.director == operator.key else 40
require board.venue == policy.venue else 41
require channel != 0 else 42
require cue != 0 else 42
require amount != 0 else 42
require raise_level <= 1 else 42
let length:u64 = data_len(board) - 20
require length % 11 == 0 else 43
let count:u64 = length / 11
require count > 0 else 43
require count <= 64 else 43
var remaining:u64 = board.bitmap
var bit:u64 = 1
var hole:u64 = count
var free_bit:u64 = 0
var selected:u64 = count
var selected_bit:u64 = 0
var level:u64 = 0
for i in 0..count limit 64
    view fixture = tail(board)[i] as Fixture
        if remaining % 2 == 0
            require is_zero(fixture) == 1 else 44
            if hole == count
                hole = i
                free_bit = bit
            end
        else
            require fixture.channel != 0 else 44
            require fixture.cue != 0 else 44
            require fixture.intensity != 0 else 44
            if fixture.channel == channel
                require selected == count else 45
                require fixture.cue == cue else 46
                selected = i
                selected_bit = bit
                level = u64(fixture.intensity)
            end
        end
    endview
    remaining = remaining / 2
    if i + 1 < count
        bit = bit * 2
    end
done
require remaining == 0 else 44
if selected == count
    require raise_level == 1 else 47
    require hole < count else 48
    selected = hole
    selected_bit = free_bit
    board.bitmap = board.bitmap + free_bit
end
if raise_level == 1
    level = level + u64(amount)
    require level <= 255 else 49
else
    require level >= u64(amount) else 50
    level = level - u64(amount)
end
if level == 0
    board.bitmap = board.bitmap - selected_bit
end
view mut target = tail(board)[selected] as Fixture
    if level == 0
        target.channel = 0
        target.cue = 0
    else
        target.channel = channel
        target.cue = cue
    end
    target.intensity = u8(level)
endview
board.revision = board.revision + 1
require level <= u64(policy.ceiling) else 51
accept
"""

HEADER = struct.Struct("<IQQ")
ROW = struct.Struct("<HQB")
REQUEST = struct.Struct("<BHQBB")
TAG = 18
VENUE = 157
CEILING = 190
MAX = 2**64 - 1


def image(rows, revision=9):
    mask = sum(1 << i for i, row in enumerate(rows) if row is not None)
    return HEADER.pack(VENUE, revision, mask) + b"".join(
        ROW.pack(*row) if row is not None else bytes(ROW.size) for row in rows
    )


def expected(before, operations):
    """Use physical rows as the ground truth. Derive the final bitmap from occupied rows."""
    _, revision, _ = HEADER.unpack_from(before)
    rows = [row if row[0] else None for row in ROW.iter_unpack(before[HEADER.size:])]
    for channel, cue, increase, amount in operations:
        active = {row[0]: i for i, row in enumerate(rows) if row}
        if channel in active:
            slot = active[channel]
            assert rows[slot][1] == cue
            level = rows[slot][2] + (amount if increase else -amount)
        else:
            assert increase
            slot = rows.index(None)
            level = amount
        assert 0 <= level <= CEILING
        rows[slot] = (channel, cue, level) if level else None
        revision += 1
    return image(rows, revision)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    elf = bundle([(TAG, LIGHTS)], outline=True, decode_first=True)
    program, board, policy = (Pubkey.new_unique() for _ in range(3))
    payer, operator = Keypair(), Keypair()
    guard = Account(10**9, struct.pack("<IB", VENUE, CEILING) + bytes(operator.pubkey()), program)
    commits = rejects = 0

    def run(name, before, *ops, error=None, writable=True, signed=True, foreign=False,
            authorized=True):
        nonlocal commits, rejects
        vm = LiteSVM()
        vm.add_program(program, elf)
        vm.airdrop(payer.pubkey(), 10**9)
        owner = Pubkey.new_unique() if foreign else program
        vm.set_account(board, Account(10**9, before, owner))
        current_policy = guard if authorized else Account(10**9, guard.data[:5] + bytes(32), program)
        vm.set_account(policy, current_policy)
        metas = [AccountMeta(operator.pubkey(), signed, False),
                 AccountMeta(board, False, writable), AccountMeta(policy, False, False)]
        calls = [Instruction(program, REQUEST.pack(TAG, *op), metas) for op in ops]
        signers = [payer, operator] if signed else [payer]
        tx = Transaction.new_signed_with_payer(calls, payer.pubkey(), signers, vm.latest_blockhash())
        result = vm.send_transaction(tx)
        failed = isinstance(result, FailedTransactionMetadata)
        assert failed == (error is not None), (name, result)
        if failed:
            message = str(result.err())
            assert f"(({len(ops) - 1}," in message, (name, message)
            assert f"Custom({error})" in message, (name, message)
            after = before
            rejects += 1
        else:
            after = expected(before, ops)
            commits += 1
        actual = vm.get_account(board)
        assert actual == Account(10**9, after, owner), name
        assert vm.get_account(policy) == current_policy, name
        assert not any((result.meta() if failed else result).inner_instructions()), name
        return actual.data

    # Reuse an interior hole before the higher vacancies, with no compaction.
    start = image([(17, 170, 22), (35, 350, 31), None, (92, MAX, 41), None])
    brighter = run("increase", start, (92, MAX, 1, 17))
    dimmer = run("decrease", brighter, (92, MAX, 0, 9))
    gap = run("release interior", dimmer, (35, 350, 0, 31))
    kept = run("preserve interior hole", gap, (92, MAX, 1, 1))
    fresh = (65000, 918, 1, 23)
    reused = run("reuse lowest hole", kept, fresh)
    assert HEADER.unpack_from(reused)[2] == 0b01011
    assert ROW.unpack_from(reused, HEADER.size + ROW.size) == (65000, 918, 23)
    run("release then reuse", start, (17, 170, 0, 22), fresh)
    run("undo release and reallocation", start, (17, 170, 0, 22), fresh,
        (65000, 918, 1, 168), error=51)

    # Every occupancy pattern at width four, including a full board.
    for mask in range(16):
        slots = [(i + 1, i + 40, 20) if mask & (1 << i) else None for i in range(4)]
        state = image(slots)
        run(("allocate", mask), state, fresh, error=48 if mask == 15 else None)
        for i, row in enumerate(slots):
            if row:
                run(("adjust", mask, i), state, (*row[:2], 1, 1))
                run(("remove", mask, i), state, (*row[:2], 0, 20))

    # Last-bit growth, release and reinsertion must fit a full u64 bitmap.
    for count in (1, 7, 19, 64):
        prefix = [(i + 1, 101 + i, 10) for i in range(count - 1)]
        partial = image(prefix + [None])
        full = run(("last slot", count), partial, fresh)
        assert HEADER.unpack_from(full)[2] == (1 << count) - 1
        empty = run(("release last", count), full, (65000, 918, 0, 23))
        assert empty == image(prefix + [None], 11)
        run(("reuse last", count), empty, (64713, MAX, 1, 145))

    for label, op, code in (
        ("zero channel", (0, 918, 1, 23), 42),
        ("zero cue", (1, 0, 1, 23), 42),
        ("zero change", (1, 918, 1, 0), 42),
        ("unknown direction", (1, 918, 2, 23), 42),
        ("stale cue", (35, 351, 1, 7), 46),
        ("inactive decrease", (2, 918, 0, 1), 47),
        ("overflow", (35, 350, 1, 255), 49),
        ("underflow", (35, 350, 0, 32), 50),
        ("late ceiling", (35, 350, 1, 160), 51),
    ):
        run(label, start, op, error=code)
    run("short header", start[:19], fresh, error=6)
    run("no slots", image([]), fresh, error=43)
    run("oversized board", image([None] * 65), fresh, error=43)
    run("partial slot", start + b"x", fresh, error=43)
    run("dirty hole", image([None])[:-1] + b"x", fresh, error=44)
    run("bitmap out of range", HEADER.pack(VENUE, 9, 2) + bytes(11), fresh, error=44)
    run("empty occupied slot", HEADER.pack(VENUE, 9, 1) + bytes(11), fresh, error=44)
    run("dirty slot after match", start[:-1] + b"x", (17, 170, 1, 3), error=44)
    run("inactive flag on live slot", HEADER.pack(VENUE, 9, 0) + ROW.pack(17, 170, 22),
        fresh, error=44)
    run("duplicate", image([(35, 350, 12), (35, 350, 15)]), (35, 350, 1, 3), error=45)
    run("counter overflow", image([None], MAX), fresh, error=11)
    run("wrong venue", struct.pack("<I", VENUE + 1) + start[4:], fresh, error=41)
    run("wrong operator", start, fresh, authorized=False, error=40)
    run("missing signature", start, fresh, signed=False, error=3)
    run("read only", start, fresh, writable=False, error=4)
    run("foreign owner", start, fresh, foreign=True, error=9)
    assert (commits, rejects) == (97, 27)
    print(f"Lighting reuse verified with {commits} commits, {rejects} rollbacks, "
          f"{len(elf)} bytes, SHA256 {sha256(elf).hexdigest()}")


if __name__ == "__main__":
    main()
