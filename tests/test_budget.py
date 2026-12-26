"""Independent policy controls. No program ID, compiler or RPC needed."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget_compat import assess, compare_limits, Plan, Verdict, metered_failure

EXHAUSTED = "TransactionErrorInstructionError((0, Fieldless(ComputationalBudgetExceeded)))"
ABORTED = "TransactionErrorInstructionError((0, Fieldless(ProgramFailedToComplete)))"


def result(limit, error=None, *, state=1, cpi=(), fee=5000, units=210000):
    return state, error, (cpi, str(limit).encode(), fee), units


def fast(limit):
    return result(limit, units=120000)


def slow(limit):
    return result(None, EXHAUSTED, units=200000, state=0) if limit is None else result(limit)


class BudgetPolicy(unittest.TestCase):
    def test_receipts_track_cost_without_excusing_different_commit_decisions(self):
        exact = result(None, units=200000)
        generic = result(None, ABORTED, units=200000, state=0)
        explicit = slow(None)
        for failure, code in ((generic, "ProgramFailedToComplete"),
                              (explicit, "ComputationalBudgetExceeded")):
            self.assertEqual(assess(failure, fast(None), 200000),
                             Verdict(False, code, None, -80000))
            self.assertEqual(assess(fast(None), failure, 200000),
                             Verdict(False, None, code, 80000))
            self.assertEqual(assess(failure, failure, 200000),
                             Verdict(True, code, code, 0))
        self.assertFalse(assess(generic, explicit, 200000).strict)
        self.assertEqual(assess(exact, fast(None), 200000), Verdict(True, None, None, -80000))

    def test_failure_instruction_state_and_calls_are_observable(self):
        original = result(None, ABORTED, state=0, cpi=(2, 3), units=200000)
        for replacement in (dict(error=ABORTED.replace("((0,", "((1,")),
                            dict(state=1), dict(cpi=(3, 2))):
            altered = dict(error=ABORTED, state=0, cpi=(2, 3), units=200000)
            altered.update(replacement)
            other = result(None, **altered)
            self.assertFalse(assess(original, other, 200000).strict)
            self.assertEqual(compare_limits(lambda _: original, lambda _: other), Plan("different"))

    def test_malformed_meter_and_partial_abort_cannot_trigger_rebuild(self):
        for units in (-1, True, 200001, 200000.0):
            with self.assertRaises(ValueError):
                assess(result(None, units=units), fast(None), 200000)
        for error in (ABORTED, EXHAUSTED, "Custom(11)"):
            self.assertEqual(compare_limits(fast, lambda n: result(n, error, units=199999)),
                             Plan("different"))

    def test_rebuilt_messages_must_bind_distinct_limits_and_state(self):
        for fake in (lambda _: result(1400000), lambda n: result(n, state=2)):
            self.assertEqual(compare_limits(lambda n: slow(n) if n is None else fake(n),
                                            lambda n: fast(n) if n is None else fake(n),
                                            effects=lambda _: ()), Plan("blocked"))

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
        for malformed in ("00", "256", "-1", "٠"):
            error = EXHAUSTED.replace("((0,", f"(({malformed},")
            self.assertIsNone(metered_failure(result(None, error, units=200000), 200000))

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
        for mismatch in (result(1, units=120000), result(None, fee=2, units=120000)):
            with self.assertRaises(ValueError):
                compare_limits(fast, lambda n: mismatch)


if __name__ == "__main__":
    unittest.main()
