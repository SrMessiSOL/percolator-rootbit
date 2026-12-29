"""Exercise the pinned selector-zero oracle on two Rootbit lowering configurations."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests"))
sys.path.insert(0, str(ROOT / "lean_core"))
from toolchain import use_rootbit

use_rootbit()
from init_dex import OPTIONS, ROUTES, bundle, compile_dex, measure


class InitDex(unittest.TestCase):
    def test_differential(self):
        image = compile_dex()
        self.assertEqual(image, bundle(ROUTES, **OPTIONS))
        rows = measure(image)
        self.assertEqual(len(rows), 42)
        self.assertEqual(sum(r["error"] is None for r in rows), 10)
        self.assertEqual(sum(bool(r["index"]) for r in rows), 4)
        self.assertEqual(sum(r["error"] is None and len(r["calls"]) == 3 for r in rows), 2)
        self.assertTrue(all(r["lean_cu"] > 0 and r["rootbit_cu"] > 0 for r in rows))
        extended = measure(image, precedence=True)
        self.assertEqual(extended[:42], rows)
        self.assertEqual(len(extended), 106)
        self.assertTrue(all(r["error"] for r in extended[42:]))
        other = measure(bundle(ROUTES, **dict(OPTIONS, register_alloc=False)))
        for a, b in zip(rows, other, strict=True):
            a.pop("rootbit_cu")
            b.pop("rootbit_cu")
            self.assertEqual(a, b)


if __name__ == "__main__":
    unittest.main()
