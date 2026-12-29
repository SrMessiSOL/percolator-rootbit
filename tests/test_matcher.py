"""Reproduce selector 23 against the pinned Lean Core ELF."""

from hashlib import sha256
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "lean_core")]
from toolchain import use_rootbit

use_rootbit()
from rb.checks.check_bundle import check_bundle
from rb.dispatch import bundle

import matcher
from matcher_cases import check_matcher
from matcher_book_cases import check_book


class Matcher(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        routes = matcher.routes() + [(12, (matcher.HERE / "liquidate.root").read_text(encoding="utf-8"))]
        errors = {
            **matcher.ERRORS, "accounts": "NotEnoughAccountKeys",
            "extra_accounts": "InvalidArgument", "instruction": "InvalidInstructionData",
            "custom.32": "InvalidAccountData", "custom.34": "ArithmeticOverflow",
            "custom.35": "InvalidArgument", "custom.50": "InvalidInstructionData",
            "custom.51": "IllegalOwner",
        }
        for name in ("ask", "bid", "dex", "market"):
            errors.update({"owner." + name: "IllegalOwner", "size." + name: "InvalidAccountData",
                           "mut." + name: "InvalidAccountData"})
        policy = dict(decode_first=True, typed_ranges=True, record_bounds=True,
                      register_alloc=True, errors=errors, trailing_inputs={s for t, s in routes if t == 23})
        cls.image = bundle(routes, **policy)
        cls.report = check_bundle(routes, cls.image, reads=True, **policy)
        cls.lean = (matcher.HERE / "fixtures/core-54c7ebe.elf").read_bytes()
        if sha256(cls.lean).hexdigest() != "02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf":
            raise ValueError("wrong Lean Core revision")

    def test_linked_handlers(self):
        self.assertEqual(len(self.report["handlers"]), 2)
        group, = [h for h in self.report["handlers"] if h["selectors"] == [23]]
        self.assertEqual(len(group["group_passes"]), 3)
        self.assertTrue(any(r["account"] == "context" and "base_pc" in r for r in group["scalar_reads"]))

    def test_zero_one(self):
        actual = check_matcher(self.lean, self.image)
        self.assertEqual((actual["success"], actual["failed"], actual["cpis"]), (38, 33, 73))

    def test_two_through_sixteen(self):
        actual = check_matcher(self.lean, self.image, bulk=True)
        self.assertEqual((actual["success"], actual["failed"], actual["cpis"]), (33, 6, 87))

    def test_settlement_fees_side_cuts_and_liquidation(self):
        actual = check_book(self.lean, self.image)
        self.assertEqual((actual["success"], actual["failed"], actual["cpis"]), (47, 10, 96))


if __name__ == "__main__":
    unittest.main()
