"""Offline paired preflight for deterministic transactions. Never submit a transaction.

The caller supplies two simulations on a fixed snapshot. Their result is
(accounts, error, (inner instructions, signed bytes, fee), consumed units).
An explicit limit changes the signed bytes. Each replay must still agree
on all observations within that pair, and preserve the successful side's
account effects, inner instructions and fee across pairs.
"""
import re
from typing import NamedTuple


class Plan(NamedTuple):
    action: str
    limit: int | None = None


class Verdict(NamedTuple):
    strict: bool
    reference_meter: str | None
    candidate_meter: str | None
    delta_cu: int


MAXIMUM = 1_400_000


def metered_failure(receipt, requested):
    """A full-meter generic abort is a reason to re-simulate, never proof of exhaustion."""
    if receipt[3] != requested or not isinstance(receipt[1], str):
        return None
    match = re.fullmatch(
        r"TransactionErrorInstructionError\(\((0|[1-9][0-9]{0,2}), "
        r"Fieldless\((ComputationalBudgetExceeded|ProgramFailedToComplete)\)\)\)", receipt[1])
    return match[2] if match and int(match[1]) <= 255 else None


def assess(reference, candidate, requested):
    """Compare a fixed message. The VM adapters independently verify rollback."""
    if type(requested) is not int or not 0 < requested <= MAXIMUM:
        raise ValueError("invalid compute limit")
    for receipt in (reference, candidate):
        if type(receipt[3]) is not int or not 0 <= receipt[3] <= requested:
            raise ValueError("invalid consumed units")
    if reference[2][1:] != candidate[2][1:]:
        raise ValueError("transactions or fees differ")
    return Verdict(reference[:3] == candidate[:3], metered_failure(reference, requested),
                   metered_failure(candidate, requested), candidate[3] - reference[3])


def compare_limits(left, right, *, limit=None, default=200_000, maximum=MAXIMUM,
                   effects=lambda r: (r[0], r[2][0])):
    requested = default if limit is None else limit
    if (type(requested) is not int or type(maximum) is not int
            or not 0 < requested <= maximum <= MAXIMUM):
        raise ValueError("invalid compute limit")

    def pair(budget):
        a, b = left(budget), right(budget)
        return a, b, assess(a, b, default if budget is None else budget)

    a, b, verdict = pair(limit)
    if verdict.strict:
        return Plan("equal" if a[1] is None else "same rejection")
    if (a[1] is None) == (b[1] is None):
        return Plan("different")
    good = a if a[1] is None else b
    if not (verdict.reference_meter or verdict.candidate_meter):
        return Plan("different")
    if requested == maximum:
        return Plan("blocked")

    def same_success(x, result):
        return (x[1] is None and result.strict and x[2][1] != good[2][1]
                and x[0] == good[0] and effects(x) == effects(good) and x[2][2] == good[2][2])

    x, y, ceiling = pair(maximum)
    if not same_success(x, ceiling):
        return Plan("blocked")
    # Local simulation only. Recheck the exact suggestion even when the
    # program reads the current budget or the instruction list.
    suggested = min(maximum, (max(requested + 1, x[3], y[3]) * 11 + 9) // 10)
    u, _, proposal = pair(suggested)
    if (not same_success(u, proposal)
            or (u[2][1] == x[2][1]) != (suggested == maximum)):
        return Plan("blocked")
    return Plan("rebuild", suggested)
