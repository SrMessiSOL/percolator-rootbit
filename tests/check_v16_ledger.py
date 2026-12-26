"""Differential checks for TopUpInsurance and SyncInsuranceLedger in one ELF."""

import csv
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_v16 import (
    Account, FailedTransactionMetadata, Instruction, LiteSVM, Meta, Transaction,
    key, market, mutate, number, original, out, owner, payer, program,
    signer, spl, system, user, vault,
)
from check_v16_insurance import cases as prior_cases, assert_effects
from check_v16_extended import history

LEDGER = key(91)
MAGIC = number(0x5045524356313600, 8)
HEAD = MAGIC + number(16, 2) + bytes([4]) + bytes(5)
MAX = 2**128 - 1


def ledger(data=bytes(176), role=program):
    return Account(10**9, data, role)


def initialized(observed, *, profit=13, loss=5, principal=200, deposited=300, tail=b""):
    return ledger(HEAD + bytes(market) + bytes(owner)
                  + b"".join(number(x) for x in (principal, deposited, 100, profit, loss, observed)) + tail)


def field(data, offset):
    return int.from_bytes(data[offset:offset + 16], "little")


def expected_ledger(before, data, amount):
    # Rebuild the exact image from original side budgets using Python integers.
    available = sum(field(data, off) - field(data, off + 32) for off in (2201, 2217))
    observed = min(field(data, 765), available)
    raw = before.data
    if raw[:8] == MAGIC:
        head = raw[:80]
        values = [field(raw, i) for i in range(80, 176, 16)]
        delta = observed - values[5]
        values[3] += max(delta, 0)
        values[4] += max(-delta, 0)
        tail = raw[176:]
    else:
        head = HEAD + bytes(market) + bytes(owner)
        values = [0] * 6
        tail = bytes(len(raw) - 176)
    values[0] += amount
    values[1] += amount
    values[5] = observed + amount
    return ledger(head + b"".join(map(number, values)) + tail)


def execute(binary, tag, case, state, amount):
    vm = LiteSVM()
    vm.add_program(program, binary)
    vm.set_account(payer.pubkey(), Account(10**10, b"", system))
    vm.set_account(owner, Account(10**7, b"", system))
    if case == "cpi_failure":
        from rb.sbpf import Assembler, elf

        stub = Assembler()
        stub.finish(77)
        vm.add_program(spl, elf(stub.encode_linked()[0]))
    topup = tag == 9
    external = not topup or len(state) == 4
    keys = [market, user, key(87) if case == "wrong_vault" else vault] if topup else [market]
    if external:
        keys.append(LEDGER)
    for k, acc in zip(keys, state, strict=True):
        vm.set_account(k, acc)
    metas = [Meta(owner, case != "unsigned", False)]
    metas.extend(Meta(k, False, case != f"readonly{i}") for i, k in enumerate(keys))
    if topup:
        metas.insert(4, Meta(spl, False, False))
    ix = Instruction(program, bytes([tag]) + (number(amount) if topup else b""), metas)
    tx = Transaction.new_signed_with_payer(
        [ix], payer.pubkey(), [payer] if case == "unsigned" else [payer, signer],
        vm.latest_blockhash(),
    )
    res = vm.send_transaction(tx)
    failed = isinstance(res, FailedTransactionMetadata)
    meta = res.meta() if failed else res
    inner = [i.instruction() for group in meta.inner_instructions() for i in group]
    accounts = [vm.get_account(k) for k in keys]
    assert vm.get_account(owner) == Account(10**7, b"", system)
    assert vm.get_account(payer.pubkey()).lamports == 10**10 - meta.fee()
    if failed:
        assert accounts == state
    elif binary is original:
        assert len(inner) == int(topup and amount != 0)
        if inner:
            call = inner[0]
            assert tx.message.account_keys[call.program_id_index] == spl
            assert bytes(call.data) == bytes([3]) + number(amount, 8)
            assert [tx.message.account_keys[i] for i in call.accounts] == [user, vault, owner]
        if topup:
            assert_effects(state[:3], accounts[:3], amount)
        else:
            assert accounts[0] == state[0]
        if external:
            assert accounts[-1] == expected_ledger(state[-1], state[0].data, amount), (tag, case)
    return (accounts, str(res.err()) if failed else None, inner, bytes(tx),
            meta.fee(), meta.compute_units_consumed())


def profiles(state):
    for mode, legs in ((1, 1), (1, 2), (1, 3), (2, 0), (3, 0)):
        # The 400-byte packed profile starts at the first asset.
        data = bytearray(400)
        data[0:3] = bytes([mode, legs, (1 << max(0, legs - 1)) - 1])
        data[24:56] = bytes(owner)
        for pos in (168, 200):
            data[pos:pos + 8] = number(1_000_000, 8)
        if mode in (1, 2):
            data[184:192] = number(10, 8)
        if mode == 1:
            data[152:168] = number(5, 8) * 2
            for n in range(legs):
                data[224 + n * 32:256 + n * 32] = bytes(key(70 + n))
        candidate = mutate(state, 0, 1190, bytes(data))
        prefix = f"profile{mode}_{legs}_"
        yield prefix + "valid", candidate
        for offset, value in (
            (0, 4), (1, 4), (2, 4), (3, 2), (8, 65535), (18, 1), (168, 0),
            (200, 10**12 + 1), (184, int(mode == 3)), (224, 0 if legs else 1),
            (152, int(mode != 1)),
        ):
            width = 8 if offset in (168, 200, 184, 152) else 2 if offset == 8 else 32 if offset == 224 else 1
            yield prefix + str(offset), mutate(candidate, 0, 1190 + offset, number(value, width))
        if legs >= 2:
            yield prefix + "duplicate", mutate(candidate, 0, 1446, bytes(key(70)))
        if legs == 3:
            yield prefix + "duplicate3", mutate(candidate, 0, 1478, bytes(key(71)))


def cases():
    for case, state, amount in prior_cases():
        yield "prior", 9, case, state, amount
        yield "fresh", 9, case, [*state, ledger()], amount
    for capacity in (1, 2, 5):
        for name, accounts in history(capacity):
            yield "sync", 54, f"{capacity}_{name}", [accounts[0], ledger()], 0

    accounts = dict(history(2))["insured"]
    start = [accounts[0], *accounts[2:]]
    for name, st in profiles(start):
        yield "profile5", 9, name, st, 7
        yield "profile6", 9, name, [*st, ledger()], 7
        yield "profile_sync", 54, name, [st[0], ledger()], 0

    valid = initialized(100000)
    entries = {
        "fresh_dirty": ledger(bytes([21]) * 176),
        "fresh_extended": ledger(bytes(211)),
        "fresh_dirty_extended": ledger(bytes([21]) * 211),
        "initialized_extended": initialized(99999, tail=b"preserve"),
        "profit": initialized(65000), "loss": initialized(150000), "flat": valid,
        "max_profit": initialized(99993, profit=MAX-7),
        "max_loss": initialized(100007, loss=MAX-7),
        "profit_overflow": initialized(99993, profit=MAX-6),
        "loss_overflow": initialized(100007, loss=MAX-6),
        "principal_overflow": initialized(100000, principal=MAX),
        "deposit_overflow": initialized(100000, deposited=MAX),
        "bad_owner": ledger(valid.data, system),
        "short_fresh": ledger(bytes(175)), "short_initialized": ledger(valid.data[:175]),
    }
    for name, off, raw in (
        ("version", 8, bytes(2)), ("kind", 10, b"\x03"), ("pad", 11, b"extra"),
        ("market_zero", 16, bytes(32)), ("authority_zero", 48, bytes(32)),
        ("market_other", 16, bytes(key(32))), ("authority_other", 48, bytes(key(34))),
    ):
        entries[name] = ledger(valid.data[:off] + raw + valid.data[off + len(raw):])
    for name, item in entries.items():
        for qty in (0, 7):
            yield "ledger", 9, name, [*start, item], qty
        yield "ledger_sync", 54, name, [start[0], item], 0
    for name in ("unsigned", "readonly0", "readonly1"):
        yield "permission", 54, name, [start[0], valid], 0
    yield "permission", 9, "readonly3", [*start, valid], 7
    for pos, value in ((2201, MAX), (2233, 3), (2249, 50001), (765, 50000)):
        st = mutate(start, 0, pos, number(value))
        yield "observe", 54, str(pos), [st[0], valid], 0
        yield "observe", 9, str(pos), [*st, valid], 7
    for pos, width, value in (
        (502, 16, 0), (550, 8, 10001), (574, 8, 10001), (598, 16, 1),
        (745, 4, 7), (498, 4, 0), (498, 4, 3), (192, 2, 10001),
        (1190, 1, 4), (1214, 32, 0),
    ):
        st = mutate(start, 0, pos, number(value, width))
        yield "sync_config", 54, f"{pos}_{value}", [st[0], valid], 0
    # Preserve a ledger generated by the original across multiple actual calls.
    st = [*start, ledger()]
    for index, qty in enumerate((7, 0, 11, 2)):
        yield "sequence", 9, f"step{index}", st, qty
        st = execute(original, 9, "", st, qty)[0]
        yield "sequence", 54, f"step{index}", [st[0], st[-1]], 0
