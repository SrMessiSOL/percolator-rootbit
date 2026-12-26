"""Inspect the exact linked executables exercised by the V16 regressions."""

from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_positions
import check_crank
import check_settlement
import check_lifecycle
import check_liquidation
import check_active
import check_distress
import check_trade_errors
import check_observations
import check_keeper
import check_cycle_trade
import check_cycle_close
import check_cycle_recovery
import check_economic
from check_v16_integrated import link_recipe
from rb.dispatch import bundle
from tools.check_bundle import check_bundle


def positions():
    return link_recipe(rust_transfers=True, joined=True, dynamic_market=True,
                       multislot=True, positions=True)


def check(name, recipe, expected):
    routes, options = recipe()
    image = bundle(routes, **options)
    if name == "positions" and sha256(image).hexdigest() != check_positions.IMAGE:
        raise ValueError("position image changed")
    if name == "economic" and sha256(image).hexdigest() != check_economic.IMAGE:
        raise ValueError("economic image changed")
    report = check_bundle(routes, image, records=True, **options)
    totals = [0, 0, 0]
    for handler in report["handlers"]:
        sites = handler["sites"]
        pcs = [pc for field in handler["assignments"] or [] for pc in field["pcs"]]
        if len(set(pcs)) != len(pcs) or not set(pcs) <= {s["pc"] for s in sites if s["kind"] == "word"}:
            raise ValueError("record mapping is not one-to-one")
        totals[0] += len(sites)
        totals[1] += len(pcs)
        totals[2] += len(handler["assignments"] or [])
    print(name, report["elf_sha256"], "sites, member words, assignments", totals, flush=True)
    if tuple(totals[:2]) != expected:
        raise ValueError(f"review linked inventory for {name}")


if __name__ == "__main__":
    check("observations", check_crank.recipe, (27, 27))
    check("settlement", check_settlement.recipe, (10, 10))
    check("liquidation", check_liquidation.recipe, (26, 26))
    check("positions", positions, (48, 39))
    check("lifecycle", check_lifecycle.recipe, (58, 49))
    check("active", check_active.recipe, (53, 53))
    check("distress", check_distress.recipe, (48, 48))
    check("trade errors", check_trade_errors.recipe, (48, 39))
    check("external and paired", check_observations.recipe, (71, 71))
    check("keeper", check_keeper.recipe, (109, 109))
    check("cycle trade", check_cycle_trade.recipe, (57, 49))
    check("cycle close", check_cycle_close.recipe, (10, 10))
    check("cycle recovery", check_cycle_recovery.recipe, (78, 78))
    check("economic", check_economic.recipe, (237, 228))
