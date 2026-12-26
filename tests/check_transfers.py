"""Deterministic LiteSVM fixture keys. Never use these keys outside tests."""
import sys
from pathlib import Path

base = Path(__file__).resolve().parent
root = base.parent
from solders.pubkey import Pubkey as Key
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.account import Account
from solders.instruction import Instruction, AccountMeta as Meta
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.system_program import ID as system


def key(n):
    return Key.from_bytes(bytes([n]) * 32)


def number(n, width=16):
    return n.to_bytes(width, "little", signed=n < 0)


def token(mint, authority, amount, delegate=False):
    return (
        bytes(mint)
        + bytes(authority)
        + number(amount, 8)
        + bytes([int(delegate)])
        + bytes(35)
        + bytes([1])
        + bytes(56)
    )


spl = Key.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
ata = Key.from_string("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL")
program, market, portfolio, user, mint = map(key, range(20, 25))
authority = Key.find_program_address([b"vault", bytes(market)], program)[0]
vault = Key.find_program_address([bytes(authority), bytes(spl), bytes(mint)], ata)[0]
signer = Keypair.from_seed(bytes([41]) * 32)
owner = signer.pubkey()
payer = Keypair.from_seed(bytes([42]) * 32)
