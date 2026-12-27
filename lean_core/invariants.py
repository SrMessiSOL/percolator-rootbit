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

    pool, insurance, buffer, rewards, gains = Ints("pool insurance buffer rewards gains")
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

    # The admissible step is finite. Every expression is monotone in the
    # nonnegative liquidation fee, so its largest intermediate is at 10,000.
    for move in range(1, 1501):
        five = 5 * move + (12 * move * move + 9999) // 10000
        assert 12 * move * move + 9999 <= MAX and 10000 * five + 9999 <= MAX
        assert five + 10000 + (10000 * five + 9999) // 10000 <= MAX
    print("Model invariants: one deposit, eight resolution allocations, 1,500 market step bounds")
