"""Use one linked image from initialization through settlement of both sides."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_v16_integrated import link_recipe
import check_settlement


def recipe():
    routes, options = link_recipe(rust_transfers=True, joined=True, dynamic_market=True,
                                   multislot=True, positions=True)
    settlement, additions = check_settlement.recipe()
    for key, value in additions["errors"].items():
        if options["errors"].get(key, value) != value:
            raise ValueError(f"incompatible error mapping for {key}")
        options["errors"][key] = value
    # Keep the longest body last to minimize the maximum branch displacement.
    return routes[:-1] + settlement + routes[-1:], options


if __name__ == "__main__":
    check_settlement.main(combined=recipe)
