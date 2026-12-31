"""Signed Core 12, 13 and 25 comparisons at the bankruptcy-buffer boundary.

Seeded books start just before settlement. Clearance and withdrawal use the
market bytes returned by the two programs. This does not prove reachability.
"""
from hashlib import sha256
import json
from pathlib import Path
from struct import pack, pack_into, unpack_from
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_candidate_thin import (
    DEX, FIRST as MARKET, PAYER, PFL, PID, Position, U, execute, fixture, leg,
)
from test_bounty_transfers import EXTERNAL, FUNDER, MINT, TOKEN, trace
from check import (
    Account, AccountMeta, DEPOSIT, FailedTransactionMetadata, Instruction,
    InstructionErrorCustom, LiteSVM, Pubkey, SLOT, Transaction, TransactionErrorInstructionError,
)
from current_core import CORE_DIGEST, CURRENT_COMPILER, TAGS, UPSTREAM
from market_model import word
from oracle import Call, expected

AUTH = FUNDER.pubkey()
VAULT, BUMP = Pubkey.find_program_address([b"dvlt", bytes(DEX)], PID)
LONG, SHORT = [Pubkey.from_bytes(bytes([n])*32) for n in (98, 99)]
LIMIT = 10*U * 1000


def close(images, rows, name, pos, other_raw, *, oi=20*U, own_raw=20*U,
          kept=0, wind=False, pool=0):
    seed, _ = fixture((pos,))
    dex = pack("<4s4B32s32sQ", b"PDEX", BUMP, 6, 0, 0, bytes(MINT), bytes(VAULT), 1)
    seed[DEX] = Account(DEPOSIT, dex, PID)
    market = bytearray(seed[MARKET].data)
    market[144:176] = bytes(AUTH)
    own, other = (320, 328) if pos.side == 1 else (328, 320)
    pack_into("<2Q", market, 320, oi, oi)
    pack_into("<Q", market, own+16, own_raw)
    pack_into("<Q", market, other+16, other_raw)
    seed[MARKET] = Account(DEPOSIT, bytes(market), PID)
    walk = Instruction(PID, bytes([12]), [AccountMeta(k, False, k != DEX) for k in (DEX, PFL, MARKET)])
    got, ref = [execute(PID, image, PAYER, seed, [walk]) for image in images]
    assert got == ref and got[0] is None, (name, got[0], ref[0], got[4], ref[4])
    _, after, fee, _, logs, tx = got
    assert not logs and after[DEX].data == dex
    # The single closed leg leaves no cache or lock, and sets the bounty flag.
    portfolio = seed[PFL].data
    assert after[PFL].data == b"PFLO" + pack("<I", 1) + portfolio[8:104] + bytes(800), name
    pack_into("<Q", market, own, kept)
    pack_into("<Q", market, other, oi if wind else kept)
    pack_into("<Q", market, own+16, own_raw-pos.units)
    pack_into("<2Q", market, 352, 2, pool)
    pack_into("<Q", market, 392, pos.buffer+pos.lock-pool)
    if wind:
        market[4] = 1
        pack_into("<Q", market, 456, SLOT)
    assert after[MARKET].data == market, name
    rows.append(dict(name=name, tx_sha256=sha256(tx).hexdigest(), fee=fee, rollback=False,
                     status=market[4], contracts=unpack_from("<2Q", market, 320),
                     units=unpack_from("<2Q", market, 336), buffer=word(market, 392)))
    return after


def payment_seed(after):
    def token(owner, amount):
        raw = pack("<32s32sQ", bytes(MINT), bytes(owner), amount) + bytes(36) + b"\1" + bytes(56)
        return Account(DEPOSIT, raw, TOKEN)

    market = after[MARKET].data
    held = word(market, 392) + word(market, 360)
    mint = bytes(36) + pack("<QBB", held, 6, 1) + bytes(36)
    seed = {MARKET: after[MARKET], DEX: after[DEX], MINT: Account(DEPOSIT, mint, TOKEN),
            VAULT: token(VAULT, held), EXTERNAL: token(AUTH, 0),
            AUTH: Account(DEPOSIT, b"", Pubkey.default())}
    for side, key in enumerate((LONG, SHORT), 1):
        header = pack("<4sI32s32s", b"PFLO", 0, bytes(DEX), bytes(key)) + bytes(64)
        row = leg(MARKET, side=side, raw=word(market, 328+8*side), mm=0, im=0, lock=0)
        seed[key] = Account(DEPOSIT, header + row + bytes(7*96), PID)
    return seed


def payout(images, rows, after, name, clears, allowed):
    seed = payment_seed(after)
    prefix = [Call(bytes([13]), (MARKET, key), (), (MARKET, key)) for key in clears]
    amount = 1
    pay = Call(pack("<BQ", 25, amount), (DEX, MARKET, AUTH, EXTERNAL, MINT, VAULT, TOKEN),
               (AUTH,), (MARKET, EXTERNAL, VAULT))
    instructions = [Instruction(PID, c.data, [AccountMeta(k, k in c.signed, k in c.writable)
                                             for k in c.keys]) for c in prefix+[pay]]
    outcomes = []
    tx = None
    for image in images:
        bank = LiteSVM()
        bank.warp_to_slot(SLOT)
        bank.add_program(PID, image)
        bank.airdrop(PAYER.pubkey(), 10**9)
        for key, record in seed.items():
            bank.set_account(key, record)
        before = {k: bank.get_account(k) for k in seed}
        if tx is None:
            tx = Transaction.new_signed_with_payer(instructions, PAYER.pubkey(), [PAYER, FUNDER],
                                                  bank.latest_blockhash())
        receipt = bank.send_transaction(tx)
        failed = isinstance(receipt, FailedTransactionMetadata)
        error = receipt.err() if failed else None
        meta = receipt.meta() if failed else receipt
        post = {k: bank.get_account(k) for k in seed}
        logs = [s for s in meta.logs() if s.startswith("Program log:")]
        transfers = trace(tx, meta)
        # The prior model covers clearing and ordinary SPL transfers. Check
        # the new refusal separately, including rollback of earlier clears.
        bad, want, events, cpis = expected(prefix+([pay] if allowed else []), before, PID, SLOT)
        assert bad is None and logs == events and transfers == cpis, (name, error, logs, transfers)
        assert bank.get_balance(PAYER.pubkey()) == 10**9 - meta.fee()
        if allowed:
            assert error is None and post == want and len(transfers) == 1, name
            for key, offset, delta in ((MARKET, 392, -amount), (VAULT, 64, -amount), (EXTERNAL, 64, amount)):
                assert word(post[key].data, offset) == word(before[key].data, offset) + delta
        else:
            assert error == TransactionErrorInstructionError(len(prefix), InstructionErrorCustom(108)), (name, error)
            assert post == before and not transfers, name
        outcomes.append((post, error, meta.fee(), meta.return_data(), logs, transfers))
    assert outcomes[0] == outcomes[1], name
    rows.append(dict(name=name, tx_sha256=sha256(bytes(tx)).hexdigest(), fee=outcomes[0][2],
                     clears=len(clears), rollback=not allowed, transfers=len(outcomes[0][-1])))


def main(project, reference):
    if not __debug__:
        raise RuntimeError("assertions required")
    output = project/"current-buffers.json"
    output.unlink(missing_ok=True)
    meta = json.loads((project/"build.json").read_bytes())
    image, lean = (project/"program.elf").read_bytes(), reference.read_bytes()
    assert meta["reference"] == UPSTREAM and meta["compiler"] == CURRENT_COMPILER
    assert meta["complete"] is True and meta["manual"] == [] and meta["generated"] == TAGS
    assert meta["elf_sha256"] == sha256(image).hexdigest() and image != lean
    assert len(lean) == 260296 and sha256(lean).hexdigest() == CORE_DIGEST
    images, rows = (image, lean), []
    broke = Position(0, True, buffer=11*U, broke=True)
    reset = close(images, rows, "debt paid, short units above limit", broke, LIMIT+1, pool=10*U)
    active = close(images, rows, "debt paid, exactly at limit", broke, LIMIT, kept=10*U, pool=10*U)
    close(images, rows, "thin short forfeits lock", Position(4*U, True, side=2), LIMIT+1)
    # Half the short side's units close exactly 10,000 contracts. Only
    # that side exceeds the new limit, by one raw unit.
    close(images, rows, "own units above limit", Position(0, True, buffer=U, units=10*U+1, side=2),
          20_000, oi=20_000, own_raw=20*U+2)
    for buffer in (0, 10*U):
        close(images, rows, f"wind down from {buffer}", Position(0, True, buffer=buffer, broke=True),
              LIMIT+1, kept=10*U, wind=True, pool=buffer)
    payout(images, rows, active, "units with contracts", (), True)
    payout(images, rows, reset, "neither cleared", (), False)
    payout(images, rows, reset, "short uncleared", (LONG,), False)
    payout(images, rows, reset, "long uncleared", (SHORT,), False)
    payout(images, rows, reset, "long then short", (LONG, SHORT), True)
    payout(images, rows, reset, "short then long", (SHORT, LONG), True)
    report = dict(reference=UPSTREAM, rootbit_sha256=meta["elf_sha256"], lean_sha256=CORE_DIGEST,
                  cases=rows, commits=sum(not row["rollback"] for row in rows),
                  rollbacks=sum(row["rollback"] for row in rows),
                  synthetic_initial_states=True, formal_equivalence=False)
    output.write_text(json.dumps(report, indent=2)+"\n")
    print("Bankruptcy buffer replay", report["commits"], "commits,", report["rollbacks"], "rollbacks")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
