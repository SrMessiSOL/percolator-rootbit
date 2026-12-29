"""Check selector 23's reservation model and signed histories on sparse portfolios."""
import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
from struct import pack_into
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tests"), str(ROOT / "lean_core")]
IMAGE = None


def packed(mask, requested):
    """Simulate the two vacancy stacks and the four-bit preflight entries."""
    free, bits = 8, 0
    for slot in reversed(range(8)):
        if not mask & (1 << slot):
            free = 16 * free + slot
            bits = 256 * bits + (1 << slot)
    if free >= 2**36 or bits >= 2**64:
        raise OverflowError("vacancy stack")
    if not mask and (free, bits) != (0x876543210, 0x8040201008040201):
        raise AssertionError("empty portfolio shortcut")
    codes, changed = 0, 0
    for i, slot in enumerate(requested):
        codes += (8 if slot is None else slot) * 16**i
        if slot is not None:
            changed += 1 << slot
    if codes >= 2**32:
        raise OverflowError("preflight")
    result = []
    for _ in requested:
        code = codes % 16
        codes //= 16
        if code == 8:
            code = free % 16
            if code < 8:
                changed += bits % 256
                free //= 16
                bits //= 256
        result.append(code)
    if changed >= 256:
        raise OverflowError("reservation")
    return result, changed


class ReservationModel(unittest.TestCase):
    def test_all_masks_and_new_or_existing_interleavings(self):
        trials = exhausted = 0
        for mask in range(256):
            live = [i for i in reversed(range(8)) if mask & (1 << i)]
            vacant = sorted(set(range(8)) - set(live))
            for order in product((False, True), repeat=8):
                if sum(order) > len(live):
                    continue
                existing, available = iter(live), iter(vacant)
                requested = [next(existing) if held else None for held in order]
                # Independent list oracle. An empty queue gives a deferred
                # rejection. A closed position never replenishes this queue.
                expected = [s if s is not None else next(available, 8) for s in requested]
                used = set(expected) - {8}
                actual, changed = packed(mask, requested)
                self.assertEqual(actual, expected, (mask, order))
                self.assertEqual(changed, sum(1 << s for s in used), (mask, order))
                trials += 1
                exhausted += 8 in expected
        self.assertEqual((trials, exhausted), (39203, 26333))


def layout(ms, positions, taker, maker, quoted=()):
    """Place complete records from the independent financial fixture in explicit slots."""
    accounts = ms.state(ms.MARKETS[:len(positions)], positions, int(bool(quoted)), quoted)
    for key, slots in ((ms.TAKER, taker), (ms.MAKER, maker)):
        if len(slots) != sum(bool(p) for p in positions) or len(set(slots) & set(range(8))) != len(slots):
            raise ValueError("expected one distinct slot per open position")
        old = accounts[key]
        data = bytearray(old.data[:136]) + bytearray(8 * 96)
        for rank, slot in enumerate(slots):
            start, dest = 136 + rank * 96, 136 + slot * 96
            data[dest:dest+96] = old.data[start:start+96]
        accounts[key] = ms.Account(old.lamports, bytes(data), old.owner)
    return accounts


def set_word(ms, accounts, key, offset, value):
    old = accounts[key]
    data = bytearray(old.data)
    pack_into("<Q", data, offset, value)
    accounts[key] = ms.Account(old.lamports, bytes(data), old.owner)


class SparseBooks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from toolchain import use_rootbit
        use_rootbit()
        import integrated
        import matcher_scale as ms
        cls.ms = ms
        lean = integrated.check.reference(integrated.HERE / "fixtures/core-54c7ebe.elf")
        image = IMAGE.read_bytes() if IMAGE else integrated.build()
        if sha256(image).hexdigest() != integrated.ELF_SHA:
            raise ValueError("wrong integrated Core image")
        cls.banks = []
        oracle = ms.responder(True)
        for binary in (lean, image):
            vm = ms.LiteSVM().with_transaction_history(0)
            vm.warp_to_slot(ms.SLOT)
            vm.airdrop(ms.PAYER.pubkey(), 10**9)
            vm.add_program(ms.PID, binary)
            vm.add_program(ms.QUOTE, oracle)
            cls.banks.append(vm)

    def replay(self, positions, slots, orders, final_slots):
        ms = self.ms
        before = layout(ms, positions, *slots)
        if final_slots is None:
            expected = before
            error = ms.TransactionErrorInstructionError(0, ms.ARG)
        else:
            after = [p + q for p, q in zip(positions, orders, strict=True)]
            expected = layout(ms, after, *final_slots, quoted=orders)
            error = None
        self.check_receipt(positions, orders, before, expected, error)

    def check_receipt(self, positions, orders, before, expected, error):
        from matcher_cases import send
        ms = self.ms
        ix = ms.instruction(ms.MARKETS[:len(positions)], orders)
        tx = ms.signed([ix], self.banks[0].latest_blockhash())
        self.assertLessEqual(len(bytes(tx)), ms.WIRE)
        lean, rootbit = [send(vm, tx, before, self.id()) for vm in self.banks]
        for result in (lean, rootbit):
            self.assertEqual(result[0], error)
            self.assertEqual(result[1], [ms.request(0, positions, orders)])
            self.assertEqual(result[2], expected)
            self.assertGreater(result[3], 0)
        self.assertEqual(lean[4], rootbit[4])

    def test_credit_on_untraded_market_decides_other_leg(self):
        from matcher_cases import InstructionErrorCustom
        ms = self.ms
        markets, positions, orders = ms.MARKETS[:2], [1000, 0], [0, 1000]
        # Each exposure requires 38 initial and 8 maintenance. Cash and
        # existing collateral total 68, leaving an 8-unit shortfall.
        for side in (ms.TAKER, ms.MAKER):
            for pool in (7, 8):
                with self.subTest(side=side, pool=pool):
                    before = ms.state(markets, positions)
                    set_word(ms, before, side, 104, 60)
                    set_word(ms, before, side, 136+64, 8)
                    set_word(ms, before, markets[0], 360, pool)
                    set_word(ms, before, markets[0], 376, 8)
                    if pool == 7:
                        expected = before
                        error = ms.TransactionErrorInstructionError(0, InstructionErrorCustom(107))
                    else:
                        expected = ms.state(markets, [1000, 1000], 1, orders)
                        expected[markets[0]] = before[markets[0]]
                        set_word(ms, expected, side, 104, 52)
                        set_word(ms, expected, side, 136+64, 8)
                        error = None
                    self.check_receipt(positions, orders, before, expected, error)

    def test_position_capacity_precedes_invalid_quantity_on_the_same_leg(self):
        from matcher_cases import DATA
        ms = self.ms
        for occupied, missing in ((7, 1), (8, 0), (8, 1)):
            with self.subTest(occupied=occupied, missing=missing):
                positions = [100] * occupied + [0]
                orders = [0] * occupied + [100]
                before = ms.state(ms.MARKETS[:len(positions)], positions)
                # The responder returns zero quantity on the requested row.
                set_word(ms, before, ms.CTX, 152, missing)
                error = ms.TransactionErrorInstructionError(0, ms.ARG if occupied == 8 else DATA)
                self.check_receipt(positions, orders, before, before, error)

    def test_look_reduce_close_increase_and_open(self):
        # Maker slot 0 closes before the final open and must stay reserved.
        self.replay([130, 0, -80, 0, 170, 0, 0, -95], ((6, 1, 4, 7), (2, 5, 0, 3)),
                    [0, 141, 30, -65, -170, 73, 0, -22], ((6, 0, 1, 2, 3, 7), (2, 1, 5, 4, 6, 3)))

    def test_all_eight_answers_fill_different_holes(self):
        self.replay([0, 91, 0, 0, 0, -60, 0, 0], ((4, 6), (7, 1)),
                    [121, -27, -131, 145, -172, 12, -92, 95],
                    ((0, 4, 1, 2, 3, 6, 5, 7), (0, 7, 2, 3, 4, 1, 5, 6)))

    def test_close_does_not_release_capacity_before_settlement(self):
        self.replay([100, 0, -140, 80, 150, 0, -95, 130, 145], ((7, 0, 5, 4, 6, 2, 3), (4, 6, 1, 2, 3, 0, 7)),
                    [-100, 117, 0, 0, 0, -88, 0, 0, 0], None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--image", type=Path)
    args, remaining = parser.parse_known_args()
    IMAGE = args.image
    unittest.main(argv=[sys.argv[0], *remaining])
