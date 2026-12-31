"""Compare signed liquidation and public close transactions on both ELFs.

These seeded positions start at settlement, following Core/Audit/Portfolio.lean
and svm-runner/src/core_close_thin_tests.rs. They do not prove reachability.
"""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from struct import pack_into, unpack_from
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_candidate_replay import LEAN, execute
from check import Account, AccountMeta, DEPOSIT, Instruction, Keypair, Pubkey, SLOT
from liquidation_model import backing
from position_cases import book, leg

U, K = 1_000_000, 2**62
PAYER = Keypair.from_seed(bytes([90])*32)
PID, DEX, PFL, TAKER, OWNER, FIRST, SECOND = [
    Pubkey.from_bytes(bytes([n])*32) for n in range(91, 98)]


@dataclass(frozen=True)
class Position:
    lock: int
    goes: bool
    buffer: int = 0
    units: int = 10*U
    price: int = 90_400_000
    move: int = 80
    gain: int = 0
    stale: bool = False
    broke: bool = False
    side: int = 1


def cases():
    # At $904 the fee is $4.52. Equality is outside the strict threshold.
    thin = Position(4*U, True)
    equal = Position(4_520_000, False)
    yield "positive lock to buffer", (thin,)
    yield "one unit below fee, short", (Position(4_519_999, True, side=2),)
    yield "exact fee", (equal,)
    yield "one unit above fee", (Position(4_520_001, False),)
    yield "smaller price step", (Position(4*U, False, move=40),)
    yield "empty lock", (Position(0, True, buffer=U, price=90*U),)
    yield "empty buffer would end market", (Position(0, False, price=90*U),)
    yield "three millionths of a contract", (Position(0, True, buffer=U, units=3, price=90*U),)
    yield "unpaid gain", (Position(4*U, False, gain=1),)
    yield "stale market", (Position(4*U, False, stale=True),)
    yield "broke and thin", (Position(0, True, buffer=11*U, broke=True), thin)
    yield "marked but still occupied", (thin, equal)


def fixture(positions):
    p = bytearray(904)
    pack_into("<4sI32s32s", p, 0, b"PFLO", 0, bytes(DEX), bytes(OWNER))
    initial = {DEX: Account(DEPOSIT, b"PDEX"+bytes(76), PID),
               TAKER: Account(DEPOSIT, b"unrelated data", OWNER)}
    markets = (FIRST, SECOND)[:len(positions)]
    totals = [0, 0, 0]
    for mid, (key, pos) in enumerate(zip(markets, positions, strict=True), 1):
        # A second long and a short counterparty keep both sides open.
        m = bytearray(book(DEX, SLOT, price=pos.price, last=SLOT-101 if pos.stale else SLOT))
        pack_into("<Q", m, 8, mid)
        pack_into("<6Q", m, 208, 1000, 500, 50, 0, pos.move, 100*U)
        pack_into("<2Q", m, 304, K, K)
        pack_into("<5Q", m, 320, 20*U, 20*U, 20*U, 20*U, 3)
        pack_into("<9Q", m, 360, 0, 0, pos.gain, 0, pos.buffer, 0, 0, 0, 0)
        initial[key] = Account(DEPOSIT, bytes(m), PID)
        # Only the broke leg owes money. Its one-dollar loss per contract
        # spends ten dollars from the buffer and credits the realized pool.
        entry = K + 10**10 if pos.broke else K
        notional = pos.units*pos.price//U
        mm, im = (notional+19)//20, (notional+9)//10
        start = 136 + (8-mid)*96
        p[start:start+96] = leg(key, side=pos.side, raw=pos.units, gain=pos.gain,
                                mm=mm, im=im, lock=pos.lock, k=entry, mid=mid)
        totals = [a+b for a,b in zip(totals, (pos.lock, mm, im))]
    pack_into("<3Q", p, 112, *totals)
    initial[PFL] = Account(DEPOSIT, bytes(p), PID)
    return initial, markets


def compare(name, positions, images):
    initial, markets = fixture(positions)
    walk = Instruction(PID, bytes([12]), [AccountMeta(k, False, k != DEX) for k in (DEX, PFL, *markets)])
    close = Instruction(PID, bytes([27]), [AccountMeta(k, False, True) for k in (PFL, TAKER)])
    empty = all(p.goes for p in positions)
    outcomes = []
    for n in range(3 if empty else 2):
        rows = [execute(PID, image, PAYER, initial, [walk]+[close]*n) for image in images]
        error, after, fee, _, logs, tx = rows[0]
        assert rows[0] == rows[1], (name, n, error, rows[1][0], logs, rows[1][4])
        outcomes.append(dict(closes=n, fee=fee, rollback=error is not None, tx_sha256=sha256(tx).hexdigest()))
        if n == 2 or (n and not empty):
            # execute() checks full rollback, including the first liquidation.
            assert error is not None and error.index == n, (name, n, error)
            continue
        assert error is None, (name, n, error)
        assert after[DEX].data == initial[DEX].data
        for mid, (key, pos) in enumerate(zip(markets, positions, strict=True), 1):
            expected = bytearray(initial[key].data)
            if pos.goes:
                # Opposing traders keep their units but lose as many contracts.
                left = 20*U-pos.units
                pack_into("<2Q", expected, 320, left, left)
                pack_into("<Q", expected, 336+8*(pos.side-1), left)
                paid = 10*U if pos.broke else 0
                pack_into("<2Q", expected, 352, 2, paid)
                pack_into("<Q", expected, 392, pos.buffer+pos.lock-paid)
            assert after[key].data == expected, (name, mid, "market")
        recipient = after[TAKER]
        assert recipient.owner == OWNER and recipient.data == initial[TAKER].data
        assert recipient.lamports == (1+n)*DEPOSIT
        if n:
            assert after[PFL] is None and logs[-1].startswith("Program log: 0x1b, ")
            continue
        p = after[PFL].data
        assert p[:4] == b"PFLO" and unpack_from("<I", p, 4)[0] == int(any(x.goes for x in positions))
        assert p[8:104] == initial[PFL].data[8:104]
        assert unpack_from("<Q", p, 104)[0] == 0
        for mid, pos in enumerate(positions, 1):
            start = 136 + (8-mid)*96
            want = bytes(96) if pos.goes else initial[PFL].data[start:start+96]
            assert p[start:start+96] == want, (name, mid, "position")
        assert unpack_from("<3Q", p, 112) == tuple(
            sum(unpack_from("<Q", p, 136+i*96+off)[0] for i in range(8)) for off in (88, 72, 80))
        assert backing(initial[PFL].data, [initial[k].data for k in markets]) == backing(
            p, [after[k].data for k in markets]), name
    return outcomes


def main(program, reference):
    if not __debug__:
        raise RuntimeError("assertions required")
    image, lean = program.read_bytes(), reference.read_bytes()
    assert len(lean) == 260200 and sha256(lean).hexdigest() == LEAN and image != lean
    rows = {name: compare(name, positions, (image, lean)) for name, positions in cases()}
    report = dict(rootbit_sha256=sha256(image).hexdigest(), lean_sha256=LEAN, cases=rows,
                  synthetic_initial_states=True, formal_equivalence=False)
    (program.parent/"thin-liquidations.json").write_text(json.dumps(report, indent=2)+"\n")
    print("Thin-liquidation replay", len(rows), "fixtures,", sum(map(len, rows.values())), "signed comparisons")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
