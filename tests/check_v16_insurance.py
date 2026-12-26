"""Frozen language trial for the five-account TopUpInsurance instruction."""

import csv
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_v16 import (
    Account, FailedTransactionMetadata, Instruction, LiteSVM, Meta, Transaction,
    base, key, market, mutate, number, original, out, owner, payer, program,
    signer, spl, system, user, vault,
)
from check_v16_extended import history


def assert_effects(before, after, amount):
    for i, acc in enumerate(before):
        data = bytearray(acc.data)
        if i == 0:
            changes = [
                (749, 16, amount), (765, 16, amount), (925, 16, amount),
                (2201, 16, amount // 2), (2217, 16, amount - amount // 2),
            ]
            if data[208]:
                changes.append((176, 16, amount))
        else:
            changes = [(64, 8, -amount if i == 1 else amount)]
        for off, width, delta in changes:
            total = int.from_bytes(data[off:off + width], "little") + delta
            data[off:off + width] = number(total, width)
        assert after[i] == Account(
            acc.lamports, bytes(data), acc.owner, acc.executable, acc.rent_epoch
        ), (i, amount, [j for j, (a, b) in enumerate(zip(data, after[i].data)) if a != b][:10])


def cases():
    for capacity in (1, 2, 5):
        for name, accounts in history(capacity):
            state = [accounts[0], *accounts[2:]]
            for amount in (0, 1, 2, 7, 500_000_000, 500_000_001, 2**64):
                yield f"market{capacity}_{name}", state, amount
    accounts = dict(history(2))["insured"]
    state = [accounts[0], *accounts[2:]]
    for case in ("unsigned", "readonly0", "readonly1", "readonly2", "wrong_vault", "cpi_failure"):
        yield case, state, 7
    yield "wrong_market_owner", [Account(10**9, state[0].data, system), *state[1:]], 7
    for i, pos in ((0, 1214), (1, 0), (1, 32), (2, 0), (2, 32)):
        yield f"key_{i}_{pos}", mutate(state, i, pos, bytes(key(48))), 7
    for pos, width, value in (
        (1214, 32, 0), (1191, 1, 1), (1192, 1, 1), (1193, 1, 2),
        (1198, 2, 10001), (1200, 2, 10001), (1204, 2, 1), (1208, 1, 1),
        (1414, 1, 1), (1557, 1, 1), (2233, 16, 50001), (2249, 16, 50001),
        (204, 1, 1), (208, 1, 1), (925, 16, 100001), (550, 8, 10001),
    ):
        for amount in (0, 7):
            yield f"market_{pos}", mutate(state, 0, pos, number(value, width)), amount
