"""Independent policy controls. No program ID, compiler or RPC needed."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget_compat import compare_limits, Plan, metered_failure

EXHAUSTED = "TransactionErrorInstructionError((0, Fieldless(ComputationalBudgetExceeded)))"
ABORTED = "TransactionErrorInstructionError((0, Fieldless(ProgramFailedToComplete)))"


def result(limit, error=None, *, state=1, cpi=(), fee=5000, units=210000):
    return state, error, (cpi, str(limit).encode(), fee), units


def fast(limit):
    return result(limit, units=120000)


def slow(limit):
    return result(None, EXHAUSTED, units=200000, state=0) if limit is None else result(limit)


class BudgetPolicy(unittest.TestCase):
    def test_equal_observations_ignore_cost(self):
        self.assertEqual(compare_limits(fast, slow, limit=300000), Plan("equal"))
        self.assertEqual(compare_limits(slow, slow), Plan("same rejection"))

    def test_rebuild_does_not_claim_equality(self):
        for left, right in ((slow, fast), (fast, slow)):
            self.assertEqual(compare_limits(left, right), Plan("rebuild", 231000))

    def test_different_rollback_or_ordinary_failure(self):
        for error in (ABORTED, "custom ComputationalBudgetExceeded", "Custom(13)"):
            self.assertEqual(compare_limits(slow, lambda n: result(n, error, units=200000)),
                             Plan("different"))
        self.assertIsNone(metered_failure(result(None, ABORTED, units=199999), 200000))
        self.assertIsNone(metered_failure(result(None, EXHAUSTED + "x", units=200000), 200000))

    def test_ceiling_and_invalid_limits(self):
        def failure(n):
            return result(n, ABORTED, units=n)
        self.assertEqual(compare_limits(failure, fast, limit=1400000), Plan("blocked"))
        for n in (True, 0, -1, 1400001, 200000.0):
            with self.assertRaises(ValueError):
                compare_limits(slow, fast, limit=n)

    def test_recheck_both_new_messages_and_preserve_original_effects(self):
        for change in (dict(fee=5001), dict(state=2), dict(cpi=(3,)), dict(error=ABORTED)):
            for when in (231000, 1400000):
                def side(n, op):
                    return result(n, **change) if n == when else op(n)
                self.assertEqual(compare_limits(lambda n: side(n, slow), lambda n: side(n, fast)),
                                 Plan("blocked"))
        self.assertEqual(compare_limits(lambda n: slow(None) if n is None else result(None),
                                        lambda n: fast(None)), Plan("blocked"))

    def test_same_wire_and_fee_required_inside_each_pair(self):
        for mismatch in (result(1), result(None, fee=2)):
            with self.assertRaises(ValueError):
                compare_limits(fast, lambda n: mismatch)


if __name__ == "__main__":
    unittest.main()
