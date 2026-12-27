"""Executable predicates for NewPfl, WindDown and Matcher from Lean Core's Audit pages.

This has no dependency on the Rootbit compiler, V16 model or generated ELF.
Keys and data are byte strings on the wire. A transaction provides the
union of privileges of its instructions, including a preceding creation.
"""

from dataclasses import dataclass

from solders.account import Account
from solders.pubkey import Pubkey


@dataclass(frozen=True)
class Call:
    data: bytes
    keys: tuple[Pubkey, ...]
    signed: tuple[Pubkey, ...]
    writable: tuple[Pubkey, ...]


def allowed_effect(call, state, pid, signed, writable, slot):
    """Return the only changed key and its entire expected data, or refuse."""
    if call.data == b"\x0e" and len(call.keys) == 1:
        key, = call.keys
        market = state[key]
        if not (key in writable and market and market.owner == pid and market.lamports
                and len(market.data) == 456 and market.data[:5] == b"MKTP\x00"):
            return None
        # Use the mathematical sum in WindDown.Allowed, independent of
        # the checked subtraction used to implement this predicate.
        last = int.from_bytes(market.data[288:296], "little")
        age = int.from_bytes(market.data[264:272], "little")
        if last + age >= slot:
            return None
        return key, b"MKTP\x01" + market.data[5:]
    if len(call.keys) != 3 or len(set(call.keys)) != 3:
        return None
    if call.data == b"\x05":
        dex, portfolio, trader = call.keys
        market = state[dex]
        account = state[portfolio]
        if not (portfolio in writable and trader in signed and portfolio in signed
                and market and market.owner == pid and market.lamports
                and len(market.data) == 80 and market.data.startswith(b"PDEX")
                and account and account.owner == pid and account.lamports
                and len(account.data) == 136 + 8 * 96 and account.data[:4] == bytes(4)):
            return None
        header = b"PFLO" + bytes(4) + bytes(dex) + bytes(trader) + bytes(64)
        return portfolio, header + bytes(8 * 96)

    if call.data == b"\x16":
        portfolio, trader, matcher = call.keys
        account = state[portfolio]
        if not (portfolio in writable and trader in signed and account
                and account.owner == pid and account.lamports
                and len(account.data) == 136 + 8 * 96 and account.data.startswith(b"PFLO")
                and account.data[40:72] == bytes(trader)):
            return None
        return portfolio, account.data[:72] + bytes(matcher) + account.data[104:]
    return None


def expected(calls, start, pid, slot, created=None):
    signed = {k for c in calls for k in c.signed}
    writable = {k for c in calls for k in c.writable}
    state = dict(start)
    if created is not None:
        key, record = created
        signed.add(key)
        writable.add(key)
        state[key] = record
    for index, call in enumerate(calls, int(created is not None)):
        effect = allowed_effect(call, state, pid, signed, writable, slot)
        if effect is None:
            return index, start
        key, data = effect
        old = state[key]
        state[key] = Account(old.lamports, data, old.owner, old.executable, old.rent_epoch)
    return None, state
