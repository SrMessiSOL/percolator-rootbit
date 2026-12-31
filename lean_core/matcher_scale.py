"""Signed selector 23 transactions at independent market and order counts."""

import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, pack_into
import sys

from solders.account import Account
from solders.address_lookup_table_account import (
    ID as TABLE_OWNER, LOOKUP_TABLE_META_SIZE, AddressLookupTable, AddressLookupTableAccount, LookupTableMeta,
)
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.message import MessageV0, MessageV1, TransactionConfig
from solders.pubkey import Pubkey
from solders.transaction import Transaction, VersionedTransaction
from solders.transaction_status import TransactionErrorInstructionError

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from matcher_cases import ARG, IX, MAGIC, RENT, SLOT, measure, responder

# Deterministic local LiteSVM fixtures only.
PAYER, USER = (Keypair.from_seed(bytes([i]) * 32) for i in (141, 142))
PID, QUOTE, DEX, TAKER, MAKER, OWNER, CTX, TABLE, *MARKETS = (
    Pubkey.from_bytes(bytes([i]) * 32) for i in range(143, 167))
MARK = 1_000_000
CAPITAL = 10_000
ZERO = 2**62
WIRE = 1232
WIRE_V1 = 4096
V1_CU_PER_STEP = 200_000
V1_LOADED_DATA_LIMIT = 1_048_576


def v1_config(steps):
    # Agave treats omitted v1 config limits as zero, so both fields must be explicit.
    return TransactionConfig(
        compute_unit_limit=min(1_400_000, V1_CU_PER_STEP * steps),
        loaded_accounts_data_size_limit=V1_LOADED_DATA_LIMIT,
    )


def lookup():
    data = (pack("<I", 1) + bytes(LookupTableMeta())).ljust(LOOKUP_TABLE_META_SIZE, b"\0")
    data += b"".join(bytes(m) for m in MARKETS)
    assert AddressLookupTable.deserialize(data).addresses == MARKETS
    return Account(RENT, data, TABLE_OWNER)


def state(markets, positions, nonce=0, quoted=(), *, include_table=True):
    """Rebuild the entire expected fixture from signed taker contracts at par."""
    dex = bytes(DEX)
    ctx = bytearray(160)
    active = [(i, q) for i, q in enumerate(positions) if q]
    if nonce:
        pack_into("<QQ", ctx, 0, MAGIC, nonce)
        for slot, qty in enumerate(q for q in quoted if q):
            pack_into("<QQ", ctx, 16 + 16*slot, MARK, abs(qty))
    accounts = {
        DEX: Account(RENT, b"PDEX" + bytes(76), PID),
        USER.pubkey(): Account(RENT, b"", Pubkey.default()),
        CTX: Account(RENT, bytes(ctx), QUOTE),
    }
    if include_table:
        accounts[TABLE] = lookup()
    for i, market in enumerate(markets):
        size = abs(positions[i])
        row = bytearray(472)
        pack_into("<4s4xQ32s", row, 0, b"MKTP", i+1, dex)
        pack_into("<14Q", row, 208, 380, 80, 1, 0, 500, 10**13, 1, 100, 500 << 32, MARK,
                  SLOT, ZERO, ZERO, ZERO)
        pack_into("<5Q", row, 320, size, size, size, size, 2 if size else 0)
        pack_into("<QQ", row, 440, SLOT, ZERO)
        accounts[market] = Account(RENT, bytes(row), PID)
    for key, holder, context, direction in ((TAKER, USER.pubkey(), Pubkey.default(), 1), (MAKER, OWNER, CTX, -1)):
        row = bytearray(904)
        pack_into("<4s4x32s32s32s", row, 0, b"PFLO", dex, bytes(holder), bytes(context))
        locked = initial = 0
        for slot, (i, q) in enumerate(active):
            size = abs(q)
            mm, im = ((size * rate + 9999) // 10000 for rate in (80, 380))
            locked += mm
            initial += im
            side = 1 if q * direction > 0 else 2
            pack_into("<BB6xQ32s6Q", row, 136 + 96*slot, 1, side, i+1, bytes(markets[i]),
                      size, ZERO, 0, mm, im, mm)
        pack_into("<4Q", row, 104, CAPITAL-locked, locked, locked, initial)
        accounts[key] = Account(RENT, bytes(row), PID)
    return accounts


def orders(n, count, first):
    # Evenly spaced active rows. Size and direction depend on rank, not capacity.
    values = [0] * n
    for rank in range(count):
        slot = ((2*rank + 1)*n) // (2*count)
        values[slot] = first * (-1)**rank * (100 + 31*rank)
    return values


def instruction(markets, values, narrow=False):
    keys = (DEX, TAKER, USER.pubkey(), MAKER, QUOTE, CTX, IX, *markets)
    writable = {TAKER, MAKER, CTX, *markets}
    last = max(i for i, q in enumerate(values) if q) if narrow else -1
    data = bytearray([23])
    for i, q in enumerate(values):
        limit = MARK
        if i == last:
            limit += -1 if q > 0 else 1
        data.extend(pack("<BBQQ", 0, q > 0, abs(q), limit))
    return Instruction(PID, bytes(data), [AccountMeta(k, k == USER.pubkey(), k in writable) for k in keys])


def request(turn, positions, values):
    """Independent six-word MatcherRequest rows, including the maker's prior exposure."""
    payload = pack("<QQ", 2 + 256*sum(q != 0 for q in values), turn+1)
    for i, q in enumerate(values):
        if q:
            maker = -positions[i]
            side = 1 if maker > 0 else 2 if maker < 0 else 0
            flags = (side << 16) | int(q > 0)
            payload += pack("<6Q", flags, i+1, abs(q), MARK, 300, abs(maker))
    return turn, QUOTE, (CTX, MAKER, IX), payload


def signed(ixs, blockhash):
    message = MessageV0.try_compile(PAYER.pubkey(), ixs, [AddressLookupTableAccount(TABLE, MARKETS)], blockhash)
    # Only market keys use the table. Every referenced inner CPI key is static.
    return VersionedTransaction(message, [PAYER, USER])


def signed_v1(ixs, blockhash, config=None):
    # SIMD-0385 v1 replaces lookup tables with inline addresses (4,096 B limit).
    message = MessageV1.try_compile(PAYER.pubkey(), ixs, blockhash, config or v1_config(len(ixs)))
    return VersionedTransaction(message, [PAYER, USER])


def boundary(blockhash, *, version=0):
    """Measure the largest fitting and first oversized legacy/v0/v1 transaction in the Core domain."""
    report = {}
    limits = {"legacy": WIRE, "v0": WIRE}
    if version == 1:
        limits["v1"] = WIRE_V1
    for turns in (1, 2, 3):
        sizes = {label: {} for label in limits}
        for n in range(1, 17):
            ixs = [instruction(MARKETS[:n], orders(n, min(n, 8), 1))] * turns
            legacy = Transaction.new_signed_with_payer(ixs, PAYER.pubkey(), [PAYER, USER], blockhash)
            sizes["legacy"][n] = len(bytes(legacy))
            sizes["v0"][n] = len(bytes(signed(ixs, blockhash)))
            if version == 1:
                tx = signed_v1(ixs, blockhash)
                # The pinned LiteSVM does not enforce the inline v1 limits.
                assert tx.message.config.compute_unit_limit == 200_000 * turns
                assert tx.message.config.loaded_accounts_data_size_limit == 1_048_576
                sizes["v1"][n] = len(bytes(tx))
        for label, lengths in sizes.items():
            limit = limits[label]
            fit = max(n for n, size in lengths.items() if size <= limit)
            assert all((n <= fit) == (size <= limit) for n, size in lengths.items())
            report[label, turns] = (fit, lengths[fit], lengths.get(fit+1))
    expected = {
        ("legacy", 1): (15, 1231, 1282), ("legacy", 2): (10, 1178, 1248), ("legacy", 3): (8, 1202, 1291),
        ("v0", 1): (16, 822, None), ("v0", 2): (16, 1138, None), ("v0", 3): (12, 1222, 1280),
    }
    if version == 1:
        expected.update({
            ("v1", 1): (16, 1294, None), ("v1", 2): (16, 1610, None), ("v1", 3): (16, 1926, None),
        })
    assert report == expected, report
    return report


def scenarios(*, version=0):
    for n in range(1, 17):
        yield n, 0, 1, "empty", (1,)
        for count in range(1, min(8, n)+1):
            for first in (1, -1):
                yield n, count, first, "open", (1,)
                yield n, count, first, "close", (1, -1)
                yield n, count, first, "rollback", (1, -1)
                if version == 1 or n <= 12:
                    yield n, count, first, "increase reduce", (1, 1, -1)
        if n >= 9:
            yield n, 9, 1, "ninth", (1,)


def compare(image, reference, *, baseline=None, version=0):
    if not __debug__:
        raise RuntimeError("assertions required")
    if version not in (0, 1):
        raise ValueError(f"unsupported transaction version: {version}")
    include_table = version == 0
    wire_limit = WIRE_V1 if version == 1 else WIRE
    oracle = responder(True)
    banks = []
    for binary in (reference, image, baseline):
        if binary is None:
            continue
        vm = LiteSVM().with_transaction_history(0)
        vm.warp_to_slot(SLOT)
        vm.airdrop(PAYER.pubkey(), 10**9)
        vm.add_program(PID, binary)
        vm.add_program(QUOTE, oracle)
        banks.append(vm)
    blockhash = banks[0].latest_blockhash()
    report = dict(total=0, success=0, failed=0, cpis=0, lean_cu=0, rootbit_cu=0,
                  lean_failed_cu=0, rootbit_failed_cu=0, wire=boundary(blockhash, version=version), rows=[],
                  responder_sha256=sha256(oracle).hexdigest())
    for n, count, first, case, turns in scenarios(version=version):
        name = (n, count, first, case)
        markets = MARKETS[:n]
        base = orders(n, count, first)
        assert sum(bool(q) for q in base) == count
        positions = [0] * n
        before = state(markets, positions, include_table=include_table)
        calls, ixs = [], []
        for turn, direction in enumerate(turns):
            values = [q*direction for q in base]
            ixs.append(instruction(markets, values, case == "rollback" and turn == 1))
            if case != "ninth":
                calls.append(request(turn, positions, values))
            positions = [p+q for p, q in zip(positions, values, strict=True)]
        fail = case in ("rollback", "ninth")
        error = TransactionErrorInstructionError(len(turns)-1, ARG) if fail else None
        expected = before if fail else state(markets, positions, len(turns), values, include_table=include_table)
        tx = signed_v1(ixs, blockhash) if version == 1 else signed(ixs, blockhash)
        size = len(bytes(tx))
        assert size <= wire_limit, (name, size)
        lean, rb = measure(banks, tx, before, name, report)
        assert lean[0] == rb[0] == error, (name, lean[0], rb[0], error)
        assert lean[1] == rb[1] == calls, (name, lean[1], rb[1], calls)
        for label, result in (("lean", lean), ("rootbit", rb)):
            assert result[2] == expected, (name, label, [k for k in expected if result[2][k] != expected[k]])
            assert result[3] > 0, (name, label, result[3])
            report[label + ("_failed_cu" if fail else "_cu")] += result[3]
        assert lean[4] == rb[4], (name, lean[4], rb[4])
        report["total"] += 1
        report["failed" if fail else "success"] += 1
        report["cpis"] += len(calls)
        report["rows"].append((*name, size, rb[3], lean[3]))
    expected_counts = (824, 616, 208, 1616) if version == 1 else (760, 552, 208, 1424)
    assert tuple(report[k] for k in ("total", "success", "failed", "cpis")) == expected_counts
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", type=int, choices=(0, 1), default=0,
                        help="transaction version: 0 (ALT, <=1232 B) or 1 (inline, <=4096 B)")
    parser.add_argument("--image", type=Path, help="Core ELF to test (default: integrated.build())")
    parser.add_argument("--reference", type=Path, help="Lean Core ELF (default: fixtures/core-521fd3c.elf)")
    args = parser.parse_args()
    import integrated
    reference = args.reference.read_bytes() if args.reference else integrated.check.reference(
        integrated.HERE / "fixtures" / "core-521fd3c.elf")
    image = args.image.read_bytes() if args.image else integrated.build()
    report = compare(image, reference, version=args.version)
    print("markets,orders,first,case,wire_bytes,rootbit_cu,lean_cu")
    for row in report.pop("rows"):
        print(*row, sep=",")
    report.pop("costs")
    print(report)
