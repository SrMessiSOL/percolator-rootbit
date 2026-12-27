"""Model-level conservation obligations. These do not certify the binary."""

from itertools import product

from z3 import And, If, Ints, Not, Solver, sat, unsat

MAX = 2**64 - 1


def prove(name, assumptions, claim):
    solver = Solver()
    solver.set(timeout=5000)
    solver.add(*assumptions)
    if solver.check() != sat:
        raise AssertionError(f"unreachable premises for {name}")
    solver.add(Not(claim))
    if solver.check() != unsat:
        raise AssertionError(f"failed to establish {name}")


def check_invariants():
    def words(*values):
        return And(*(And(0 <= v, v <= MAX) for v in values))

    source, vault, held, amount = Ints("source vault held amount")
    # Assume a classic fee-free TransferChecked between distinct accounts.
    # Its success includes liquidity in the source and space in the vault.
    paid = source - amount
    received = vault + amount
    credited = held + amount
    prove("deposit", [words(source, vault, held, amount), amount > 0,
                      source >= amount, received <= MAX, amount <= MAX - held],
          And(words(paid, received, credited), paid + received == source + vault,
              received - credited == vault - held, credited - held == amount))

    # An authorized payout debits exactly one ledger and the same vault.
    # The amount is fixed before CPI, including a zero request for all rewards.
    dest, asked = Ints("dest asked")
    for claim in (False, True):
        effective = If(asked == 0, held, asked) if claim else asked
        remaining, reserve, final = held - effective, vault - effective, dest + effective
        prove(f"payout debit {claim}",
              [words(held, asked), 0 < effective, effective <= held],
              And(words(remaining), remaining + effective == held,
                  If(asked == 0, remaining == 0, remaining < held)))
        prove(f"payout settlement {claim}",
              [words(held, asked, vault, dest), 0 < effective, effective <= held,
               effective <= vault, final <= MAX],
              And(words(reserve, final), reserve + final == vault + dest,
                  reserve - remaining == vault - held, final - dest == held - remaining))

    locked, margin = Ints("locked margin")
    free = held - amount
    prove("collateral after position readiness", [words(held, amount, locked, margin), 0 < amount,
          amount <= held, locked <= MAX - free, free + locked >= margin],
          And(words(free, free + locked), free + locked - margin >= 0,
              free + locked + amount == held + locked))

    place, other, word = Ints("place other word")
    start = 136 + place * 96
    address = start + word * 8
    neighbour = 136 + other * 96
    prove("position word containment and separation",
          [0 <= place, place < 8, 0 <= word, word < 12, 0 <= other, other < 8, place != other],
          And(136 <= start, start <= address, address + 8 <= start + 96, start + 96 <= 904,
              (address + 8 <= neighbour) | (neighbour + 96 <= address)))
    prove("release lock", [words(held, locked, amount), amount <= locked, amount <= MAX - held],
          And(words(held + amount, locked - amount), (held + amount) + (locked - amount) == held + locked))

    pool, insurance, buffer, rewards, gains = Ints("pool insurance buffer rewards gains")
    gain, payment = Ints("gain payment")
    # The ratio calculation supplies payment. A final claim applies the
    # resolution allocation below to the reduced pool with zero gains.
    prove("credit closed position", [words(held, pool, gains, gain, payment),
          gain <= gains, payment <= pool, payment <= MAX - held],
          And(words(held + payment, pool - payment, gains - gain),
              (held + payment) + (pool - payment) == held + pool, (gains - gain == 0) == (gain == gains)))
    old_total = pool + insurance + buffer + rewards
    for insurer, provider, recipient in product((False, True), repeat=3):
        # Reconcile the branch-based allocation with Lean's HandOn formulas.
        loose = 0 if provider else buffer
        kept = insurance if insurer else 0
        to_ins = (pool if insurer else 0) + (loose if insurer and not recipient else 0)
        orphan = 0 if insurer else insurance
        to_rewards = pool + loose - to_ins + orphan
        updated = (0, kept + to_ins, buffer - loose, rewards + to_rewards)
        next_ins = insurance + pool + (0 if recipient else loose) if insurer else 0
        next_rewards = rewards + ((loose if recipient else 0) if insurer else insurance + pool + loose)
        # With gains still due, the entry only freezes a payout ratio.
        denominator = gains
        numerator = If(pool < gains, pool, gains)
        final = [If(gains == 0, v, old) for v, old in
                 zip(updated, (pool, insurance, buffer, rewards), strict=True)]
        prove(f"resolution {insurer, provider, recipient}",
              [words(pool, insurance, buffer, rewards, gains)],
              And(sum(final) == old_total, next_ins == updated[1],
                  next_rewards == updated[3], 0 <= numerator, numerator <= denominator,
                  numerator <= pool,
                  words(*final) == ((gains > 0) | And(next_ins <= MAX, next_rewards <= MAX))))

    # Oracle index changes use a reflected remainder for a paying side.
    # After removing a multiple of parts, one more unit is either spent
    # or retained. Prove both the carry decision and the residual amount.
    parts, residue, step = Ints("parts residue step")
    remaining = residue - step
    reflected = parts - 1 - residue + step
    carry = reflected >= parts
    actual = parts - 1 - If(carry, reflected - parts, reflected)
    prove("oracle paying-side residual", [1 <= parts, parts <= MAX,
          0 <= residue, residue < parts, 0 <= step, step < parts],
          And(carry == (residue < step), actual == If(remaining < 0, remaining + parts, remaining),
              0 <= actual, actual < parts))

    # Once all outstanding debt fits in free capital, every individual
    # collection succeeds with respect to the trader's ability to pay.
    # Only the surplus can enter a lock. Market balances are separately checked.
    debt, this, spare, need = Ints("debt this spare need")
    more = If(spare < need, spare, need)
    prove("refresh debt priority", [words(debt, this, spare, need),
          debt < MAX, this <= debt, debt + spare <= MAX],
          And(this <= debt + spare, words(debt - this, spare - more, more),
              this + more + (debt - this) + (spare - more) == debt + spare))

    # The admissible step is finite. Every expression is monotone in the
    # nonnegative liquidation fee, so its largest intermediate is at 10,000.
    for move in range(1, 1501):
        five = 5 * move + (12 * move * move + 9999) // 10000
        assert 12 * move * move + 9999 <= MAX and 10000 * five + 9999 <= MAX
        assert five + 10000 + (10000 * five + 9999) // 10000 <= MAX
    print("Model invariants: deposit, payout, collateral, position bounds, release and claim, "
          "oracle residual, refresh priority, eight resolutions, 1,500 market steps")
