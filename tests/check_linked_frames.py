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
    economic = {"economic": check_economic.IMAGE, "without outlining": check_economic.UNSHARED}
    if name in economic and sha256(image).hexdigest() != economic[name]:
        raise ValueError(f"{name} image changed")
    report = check_bundle(routes, image, records=True, **options)
    totals = [0, 0, 0]
    closures = []
    for handler in report["handlers"]:
        sites = handler["sites"]
        for site in sites:
            if site["kind"] == "close":
                from check_write_frames import check_closure
                check_closure(site)
                closures.append(handler["selectors"])
        pcs = [pc for field in handler["assignments"] or [] for pc in field["pcs"]]
        if len(set(pcs)) != len(pcs) or not set(pcs) <= {s["pc"] for s in sites if s["kind"] == "word"}:
            raise ValueError("record mapping is not one-to-one")
        totals[0] += len(sites)
        totals[1] += len(pcs)
        totals[2] += len(handler["assignments"] or [])
    print(name, report["elf_sha256"], "sites, member words, assignments", totals, flush=True)
    if tuple(totals[:2]) != expected:
        raise ValueError(f"review linked inventory for {name}")
    if closures != ([[8]] if name in economic else []):
        raise ValueError("review linked closures")
    if name in economic and totals[2] != 324:
        raise ValueError("review typed economic assignments")
    return len(image)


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
    check("peer exit", check_economic.peer_exit.recipe, (38, 38))
    check("forced exit", check_economic.recover_exit.recipe, (10, 10))
    check("fee policies", check_economic.fees.recipe, (4, 4))
    plain = check("without outlining", lambda: check_economic.recipe(outline=False), (470, 460))
    compact = check("economic", check_economic.recipe, (470, 460))
    if compact >= plain:
        raise ValueError("economic bundle failed to shrink")
    print("ELF bytes with and without outlining", compact, plain)
