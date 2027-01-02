"""Arithmetic obligations for Core 521fd3c, independent of its compiler.

Compare the branch and checked-width arithmetic used for payout with the
natural-number specification in Audit/Positions and Audit/PotPayout. Assume
valid records, signer and transfer preconditions and a positive request no
larger than the pot. Clock statements assume a successful slot read.
These are model lemmas, not proofs about the program, its ELF or a CPI.
"""

from pathlib import Path
import sys

import z3 as z

MAX = 2**64 - 1
WIDE = 2**128 - 1
SCALE = 1_000_000
BPS = 10_000


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def prove(name, domain, claim, logic="QF_LIA", *, timeout_ms=10_000):
    s = z.SolverFor(logic)
    s.set(timeout=timeout_ms)
    s.add(domain)
    require(s.check() == z.sat, f"{name}: unreachable or unknown premises")
    s.add(z.Not(claim))
    result = s.check()
    if result != z.unsat:
        raise AssertionError((name, result, s.model() if result == z.sat else s.reason_unknown()))
    print("PROVED", name)


def mutation(name, domain, expected, mutant):
    s = z.SolverFor("QF_LIA")
    s.set(timeout=10_000)
    s.add(domain, z.Not(expected), mutant)
    require(s.check() == z.sat, f"{name}: missing concrete counterexample")
    print("MUTATION REJECTED", name, s.model())


def words(*xs):
    return z.And(*(z.And(0 <= x, x <= MAX) for x in xs))


def least(a, b):
    return z.If(a <= b, a, b)


def products():
    # This stronger real-arithmetic lemma applies to integer products too.
    # It permits replacing products by ordered, bounded integer variables
    # below, keeping all divisions in quantifier-free linear arithmetic.
    x, y, rate = z.Reals("x y rate")
    prove("monotone products and room for both rounding increments",
          z.And(words(x, y, rate), x <= y),
          z.And(0 <= x * rate, x * rate <= y * rate, y * rate <= MAX**2,
                y * rate + SCALE - 1 <= WIDE, y * rate + BPS - 1 <= WIDE),
          "QF_NRA")


def insurance():
    after, middle, held, lent = z.Ints("after middle held lent")

    def basis(capital):
        return z.If(capital <= MAX - lent, capital + lent, MAX)

    capitals = z.And(words(after, middle, held, lent), after <= middle, middle <= held)
    prove("saturated insured basis and smaller withdrawals",
          capitals,
          z.And(basis(after) == least(after + lent, MAX),
                words(basis(after), basis(middle), basis(held)),
                basis(after) <= basis(middle), basis(middle) <= basis(held)))

    # All products here are basis * maxFrontBps for the same unsigned rate.
    # The two lemmas above imply this order even if the basis saturates.
    p, q, r = z.Ints("after_product middle_product prior_product")
    order = z.And(0 <= p, p <= q, q <= r, r <= MAX**2)
    prove("credit limits stay representable as insurance leaves",
          z.And(order, r / BPS <= MAX),
          z.And(words(p / BPS, q / BPS, r / BPS), p / BPS <= q / BPS, q / BPS <= r / BPS))

    cash, gains, status = z.Ints("cash gains status")

    def program_funds(capital, product):
        limit = product / BPS
        credit = z.If(limit > lent, least(limit - lent, capital), 0)
        return cash + credit

    def audit_funds(capital, product):
        available = product / BPS - lent
        return cash + least(capital, z.If(available < 0, 0, available))

    before = audit_funds(held, r)
    final = audit_funds(after, p)
    partial = audit_funds(middle, q)
    domain = z.And(capitals, order, words(cash, gains), 0 <= status, status < 256, after < held)
    countable = z.And(r / BPS <= MAX, before <= MAX)
    prove("payable funds are monotone including unfunded and capped pools", domain,
          z.And(0 <= final, final <= partial, partial <= before))
    protected = least(gains, before)
    permitted = z.And(countable, z.Or(status == 2, protected <= final))
    initial_funds, post_funds = program_funds(held, r), program_funds(after, p)
    checked = z.And(words(r / BPS, p / BPS, initial_funds, post_funds),
                    least(z.If(status == 2, 0, gains), initial_funds) <= post_funds)
    prove("checked withdrawal iff Countable and insured gains remain covered", domain,
          checked == permitted)
    prove("an unresolved payout preserves payable gains, including for every smaller amount",
          z.And(domain, checked, status != 2),
          z.And(least(gains, final) == protected, least(gains, partial) == protected,
                words(partial, q / BPS)))
    # Fixture: 27 insurance, 3 already lent, 50% cap, 2 cash, 9 owed.
    # Withdrawing 11 leaves only 8 payable. A check using the new funds
    # on both sides accepts it.
    mutation("calculate the protection threshold after the debit",
             z.And(domain, held == 27, after == 16, middle == 17, lent == 3, status == 0,
                   cash == 2, gains == 9, r == 30*5000, q == 20*5000, p == 19*5000),
             permitted, z.And(countable, least(gains, final) <= final))


def buffer():
    # Apply the same lemma twice, first to max(longs, shorts) * mark,
    # then to a representable openWorth * minBufferBps.
    product, left = z.Ints("product left")
    for divisor in (SCALE, BPS):
        rounded = (product + divisor - 1) / divisor
        mathematical = -((-product) / divisor)
        prove(f"exact upward division by {divisor}",
              z.And(0 <= product, product <= MAX**2, words(left)),
              z.And(rounded == mathematical, rounded >= 0,
                    (rounded <= left) == (product <= left * divisor),
                    (rounded == 0) == (product == 0)))
    longs, shorts = z.Ints("longs shorts")
    side = z.If(shorts > longs, shorts, longs)
    prove("both sides bounded by the selected contracts", words(longs, shorts),
          z.And(side >= longs, side >= shorts, z.Or(side == longs, side == shorts), words(side)))
    raw, share = z.Ints("raw share")
    # If the first ceiling overflows, the second product is never needed.
    domain = z.And(words(left), 0 <= raw, raw <= MAX**2, 0 <= share, share <= MAX**2)
    checked = z.And((raw + SCALE - 1) / SCALE <= MAX,
                    (share + BPS - 1) / BPS <= MAX, (share + BPS - 1) / BPS <= left)
    prove("buffer guard iff open worth fits and the post-balance covers the share",
          domain, checked == z.And(-((-raw) / SCALE) <= MAX, -((-share) / BPS) <= left))
    mutation("round only once instead of at both scales",
             z.And(domain, raw == 2 * 1_000_001, share == ((raw + SCALE - 1) / SCALE) * 4000, left == 1),
             checked, (raw * 4000 + SCALE * BPS - 1) / (SCALE * BPS) <= left)
    mutation("ignore opening value overflow at a zero share",
             z.And(domain, raw == MAX * (SCALE + 1), share == 0, left == 0),
             checked, (share + BPS - 1) / BPS <= left)


def clocks():
    last, age, now, since = z.Ints("last age now since")
    domain = words(last, age, now, since)
    prove("wind-down eligibility without wrapped timestamp addition", domain,
          z.And(last <= now, age < now - last) == (last + age < now))
    prove("resolution requires at least one elapsed slot without wrap", domain,
          (since < now) == (since + 1 <= now))
    mutation("permit same-slot resolution", z.And(domain, since == now), since < now, since <= now)


def check_fixtures():
    """Bridge the hand-selected payment scenarios to the executable oracle."""
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from solders.pubkey import Pubkey
    from market_cases import market_cases
    from market_model import backing_allows, word

    keys = [Pubkey.from_bytes(bytes([i]) * 32) for i in range(1, 7)]
    market = keys[4]
    outcomes = []
    for name, calls, failure, state in market_cases(*keys, 10**8, 500_000_000):
        if not name.startswith(("insurance exact", "insurance backing", "resolved insurance",
                                "wind down keeps", "underfunded", "saturated", "unrepresentable",
                                "buffer exact", "buffer backing", "buffer released", "backing failure")):
            continue
        data = state[market].data
        offset = {9: 368, 25: 392}[calls[0].data[0]]
        for index, call in enumerate(calls):
            remaining = word(data, offset) - word(call.data, 1)
            allowed = backing_allows(data, call.data[0], remaining)
            require(allowed == (failure != index), (name, index, remaining))
            if allowed:
                data = data[:offset] + remaining.to_bytes(8, "little") + data[offset+8:]
        outcomes.append(failure is None)
    require((len(outcomes), sum(outcomes)) == (14, 6), outcomes)
    print("Matched 14 payout scenarios to the executable oracle, 6 commits and 8 refusals")


if __name__ == "__main__":
    products()
    insurance()
    buffer()
    clocks()
    check_fixtures()
