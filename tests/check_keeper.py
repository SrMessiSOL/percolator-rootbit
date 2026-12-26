"""Replay the same tag in a single program across three Crank wire layouts."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_active as active
import check_crank as marks
import check_distress as distress
import check_observations as observations
from check_settlement import Transcript, environment, source

REFERENCE = "1fc9ee5ea50c891004b0132eae9f5b1c380aaf129d93244c0f2e77ab07727085"
PARTIAL = "3b628340aee825203230c6d33b146d78b5eb9acf28750bc2ab0b4407511a6631"


def recipe():
    active_routes, options = active.recipe()
    close_routes, close_options = distress.recipe()
    assert close_options["errors"]["custom.51"] == options["errors"]["custom.51"]
    options.update(wire_variants=True)
    for key in ("custom.46", "custom.47", "custom.48"):
        assert key not in options["errors"]
        options["errors"][key] = close_options["errors"][key]
    # Keep the largest handler last for signed 16-bit dispatcher branches.
    refresh, *other = active_routes
    assert refresh[0] == 5
    pair = (5, source(HERE.parent / "src" / "pair_crank_v16.root"))
    return [*other, pair, *close_routes, refresh], options


def main():
    v, reference_only = environment()
    marks.v = v
    suite = Transcript(v, recipe, reference_only)
    active.distressed(v, suite, liquidate=True)
    seeds = json.loads(marks.SEEDS.read_text())
    for name, count in (("flat", 3), ("large", 14)):
        state = marks.deserialize(seeds[name])
        observations.pairs(v, suite, state, count)
        ix = observations.crank(v, [1, 0])
        single = marks.crank(asset=0)
        suite.run(("mixed", name), state, [single, ix], slot=1)
        for size in (0, 1, 9, 11, 12, 14, 15, 17):
            bad = v.Instruction(v.program, (ix.data + bytes(1))[:size], ix.accounts)
            suite.run(("unknown width", name, size), state, [single, ix, bad],
                      slot=1, success=False)
        # Valid size with a contradictory embedded count must never fall through.
        for size in (10, 13):
            bad = v.Instruction(v.program, ix.data[:size], ix.accounts)
            suite.run(("wrong count", name, size), state, [bad], slot=1, success=False)
    suite.finish(REFERENCE, reference_only)
    combined = Transcript(v, recipe, reference_only)
    active.partial(v, combined)
    combined.finish(PARTIAL, reference_only)
    if not reference_only:
        prior = marks.Replay(suite.image, v.original)
        prior.run()
        assert prior.digest.hexdigest() == marks.TRANSCRIPT
        active.main(combined=recipe)
        distress.main(combined=recipe)


if __name__ == "__main__":
    main()
