"""Replay the frozen 30-tag workload against both compiler policies."""
from hashlib import sha256
from pathlib import Path
import sys

OLD = "9e2096f6d4fd937333e953cdb3bbed77c982c7dbc242242078554826889e15ac"
NEW = "70ddda1c831b37735330b2d9e2adce028cbc1a70cc2d4be4b340562911798666"


def main():
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit("python -I tests/check_register_baseline.py FROZEN_CHECKOUT [RUST_BUILD]")
    tests = Path(sys.argv.pop(1)).resolve() / "tests"
    sys.path.insert(0, str(tests))
    import check_economic as frozen
    assert Path(frozen.__file__).resolve() == tests / "check_economic.py"
    assert frozen.IMAGE == OLD
    from rb.dispatch import bundle
    from tools.profile_elf import profile

    # Keep the historical runner and every digest unchanged. Execute a
    # shadow image on each identical pre-state before returning the
    # original receipt to that runner. Reference invocations pass through.
    stats = [0, 0, 0]

    class Paired(frozen.Transcript):
        def __init__(self, vm, recipe, reference_only):
            super().__init__(vm, recipe, reference_only)
            assert not reference_only and sha256(self.image).hexdigest() == OLD
            routes, options = recipe()
            candidate = bundle(routes, register_alloc=True, **options)
            assert sha256(candidate).hexdigest() == NEW
            assert len(candidate) < len(self.image)
            for image in (self.image, candidate):
                report = profile(image)
                print("Frozen 30 tags", report["elf_bytes"], "direct frame bytes",
                      report["stack_bytes"], report["sha256"], flush=True)
            execute = vm.execute

            def paired(image, *args, **kwargs):
                before = execute(image, *args, **kwargs)
                if image is self.image:
                    after = execute(candidate, *args, **kwargs)
                    assert before[:-1] == after[:-1], ("receipt", stats[0])
                    assert after[-1] <= before[-1], ("compute", stats[0], after[-1], before[-1])
                    stats[0] += 1
                    stats[1] += after[-1] < before[-1]
                    stats[2] += before[-1] - after[-1]
                return before

            vm.execute = paired

    frozen.Transcript = Paired
    frozen.main()
    assert stats[0] >= 2321 + 281 and stats[1] > 0
    print("Frozen executions, cheaper, aggregate CU saved including controls", stats)


if __name__ == "__main__":
    main()
