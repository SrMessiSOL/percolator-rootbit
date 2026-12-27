"""Compose the taker-only ABI with the same Rootbit fill as signed trading."""
from pathlib import Path


HERE = Path(__file__).resolve().parent
ERRORS = {
    "target.instructions": "InvalidArgument",
    "signer.buyer": "MissingRequiredSignature",
    "owner.context": "IllegalOwner",
    "size.context": "InvalidAccountData",
    "mut.context": "InvalidAccountData",
    "alias.ask.bid": "InvalidArgument",
}


def block(source, start, stop=None):
    if source.count(start) != 1 or (stop and source.count(stop) != 1):
        raise ValueError("ambiguous shared trade fragment " + start)
    at = source.index(start)
    return source[at:source.index(stop, at) if stop else None]


def routes():
    from matcher_book import source
    return [(23, source())]
