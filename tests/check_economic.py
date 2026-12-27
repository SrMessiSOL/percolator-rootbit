"""One ELF from empty V16 accounts through payments or recovery."""
from hashlib import sha256
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_active as active
import check_claims as claims
import check_crank as marks
import check_cycle_budget as limits
import check_cycle_close as closing
import check_cycle_recovery as recovery
import check_cycle_trade as trading
import check_distress as distress
import check_fee_policies as fees
import check_keeper as keeper
import check_many_live as many
import check_mixed_flows as mixed
import check_mixed_followup as followup
import check_multi_live as multi
import check_next_tags as next_tags
import check_extra_tag as extra_tag
import check_variable_legs as variable
import check_observations as observations
import check_peer_exit as peer_exit
import check_portfolio_close as portfolio_close
import check_recover_exit as recover_exit
import check_settlement as settlement
import check_trade_errors as positions
from check_settlement import environment, opening, source, Transcript

IMAGE = "89dacb4608474fa60f6a656ea8496f8e653a71d72231e429f878f83d0191bbb4"
UNSHARED = "c2fe5f5065c03726d09d4a372f0d7a20ed308d294f431aa29a0d6c81748b8e37"
BRIDGE = "c853002155c4076e29f4a7daf31ad30da11554c7739bb9ba89f57ce158226fcf"
CLAIMS = "f045762be856d69ad98097c87db7ec6f00a8b9543f43e85f12d49976bfa072fc"
LOSSES = "18209fc8660701f3caddee18e9e395bdeb384725f7aa44adff1c62bae4643fa9"


def handler(name):
    return source(HERE.parent / "src" / (name + "_v16.root"))


def recipe(*, outline=True):
    routes, options = positions.recipe()
    # Matching the exact declared arity prevents an optional provider
    # ledger being accepted as an unexamined suffix on a deposit.
    # Share only code outside the retained dynamic write intervals.
    options.update(long_dispatch=True, wire_variants=True, allow_extra_accounts=False, outline=outline,
                   repeats=outline, match_by_content=outline, compact_math=True, register_alloc=True,
                   counted_inputs={handler("many_live"): ("count", "hints", 3, 3)},
                   handler_errors={})
    errors = options["errors"]
    assert routes[-1][0] == 6
    routes[-1] = (6, handler("cycle_trade"))

    def add(tag, body, codes):
        local = {}
        for key, value in codes.items():
            if key.startswith("custom."):
                if errors.get(key) != value:
                    local[key] = value
            elif key not in errors:
                errors[key] = value
            elif errors[key] != value:
                raise ValueError(f"conflicting ABI error for {key}")
        options["handler_errors"][body] = local
        routes.append((tag, body))

    # Keep the zero-hint route from the recovery profile. The other
    # layouts share tag 5 and are distinguished by width and arity.
    for make in (closing.recipe, recovery.recipe):
        entries, extra = make()
        for tag, body in entries:
            add(tag, body, extra["errors"])
    entries, extra = keeper.recipe()
    for tag, body in entries:
        if tag == 5 and body == handler("distress"):
            continue
        if tag == 5 and body == handler("pair_crank"):
            body = handler("multi_live")
            add(tag, handler("many_live"), {**extra["errors"], "custom.82": 22})
        if tag == 5 and body == handler("active_crank"):
            body = handler("cycle_active")
            add(tag, body, {**extra["errors"], "custom.52": "NotEnoughAccountKeys"})
            continue
        if tag == 63:
            body = handler("cycle_push")
        add(tag, body, extra["errors"])
    entries, extra = observations.recipe()
    for tag, body in entries:
        if tag == 34 or (tag == 5 and body == handler("hybrid_crank")):
            add(tag, body, extra["errors"])
    for make in (peer_exit.recipe, recover_exit.recipe, fees.recipe, next_tags.recipe):
        entries, extra = make()
        for tag, body in entries:
            add(tag, body, extra["errors"])
    add(8, handler("close_portfolio"), {"signer.closer": 6})
    entries, extra = extra_tag.recipe()
    for tag, body in entries:
        add(tag, body, extra["errors"])
    assert sorted(tag for tag, _ in routes) == [
        0, 1, 3, 4, 5, 5, 5, 5, 5, 6, 8, 9, 9, 19, 24, 30, 32, 34, 37, 38, 39, 40,
        43, 44, 45, 49, 51, 54, 55, 58, 59, 60, 62, 63, 64, 65,
    ]
    return routes, options


def bridge(v, suite):
    both = [v.signer, v.peer]
    for slots, selected, sign in ((3, 0, 1), (3, 2, -1), (14, 13, 1), (14, 0, -1)):
        case = (slots, selected, sign)
        state = suite.run(("setup", case), v.address_data(slots), opening.setup(slots), both, 0, cpi=3)
        state = suite.run(("configure", case), state, [marks.mark(62, 1_000_000, selected)], [v.signer], 0)
        state = suite.run(("first", case), state, [opening.trade(selected, sign * 1_000_000)], both, 0)
        others = [i for i in range(slots) if i != selected]
        for i in others:
            state = suite.run(("open", case, i), state, [opening.trade(i, -100_000-i)], both, 0)
        for key in (v.portfolio, v.peer_portfolio):
            assert v.read(state[key], 348) == (1 << slots) - 1
        for i in reversed(others):
            state = suite.run(("reduce", case, i), state, [opening.trade(i, 100_000+i)], both, 0)
        for key in (v.portfolio, v.peer_portfolio):
            assert v.read(state[key], 348) == 1
        move = marks.mark(63, 1_100_000, selected)
        ops = [marks.crank(selected, target=p) for p in (v.portfolio, v.peer_portfolio)]
        after = suite.run(("atomic", case), state, [move, *ops], [v.signer], 1)
        winner, loser = (v.portfolio, v.peer_portfolio) if sign > 0 else (v.peer_portfolio, v.portfolio)
        assert opening.value(after[winner].data, 164) == 100_000
        assert opening.value(state[loser].data, 148) - opening.value(after[loser].data, 148) == 100_000
        assert after[v.vault] == state[v.vault]
        suite.run(("late", case), state, [move, *ops, v.instruction(b"\xff", [v.market])],
                  [v.signer], 1, success=False)


def manual(v, suite):
    settlement.replay(v, suite, suite.image)


def feeds(v, suite):
    seeds = json.loads(marks.SEEDS.read_text())
    for name, count in (("flat", 3), ("large", 14)):
        seed = marks.generate(name, suite.image)
        assert seed == marks.deserialize(seeds[name])
        observations.pairs(v, suite, seed, count)
        for asset in (0, count - 1):
            observations.external(v, suite, seed, asset)


def positive(v, suite):
    for i, (q, price, domain, reserve) in enumerate(claims.CASES):
        both = [v.signer, v.peer]
        state = suite.run(("setup", i), v.address_data(1), opening.setup(1), both, 0, cpi=3)
        state = suite.run(("configure", i), state, [marks.mark(62, 1_000_000)], [v.signer], 0)
        state = suite.run(("position", i), state, [opening.trade(0, q)], both, 0)
        funded = suite.run(("reserve", i), state, [claims.topup(v, domain, reserve)],
                           [v.signer], 0, cpi=int(bool(reserve)))
        claims.reconcile(v, funded)
        update = marks.mark(63, price)
        ops = [marks.crank(target=p) for p in (v.portfolio, v.peer_portfolio)]
        fresh = suite.run(("price", i), funded, [update], [v.signer], 1)
        for j, ix in enumerate(ops):
            fresh = suite.run(("refresh", i, j), fresh, [ix], [], 1)
        atomic = suite.run(("atomic refresh", i), funded, [update, *ops], [v.signer], 1)
        assert all(atomic[k] == fresh[k] for k in fresh if k != v.PAYER)
        assert fresh[v.vault] == funded[v.vault]
        ready = suite.run(("resolve", i), fresh, [v.instruction(b"\x13", [v.market])], [v.signer], 3)
        claims.check_close(v, suite, ready, i, q, price)


def losses(v, suite):
    for name, case in distress.CASES.items():
        state, steps = distress.history(v, case)
        for i, (ops, signers, slot) in enumerate(steps):
            before = state
            state = suite.run((name, i), before, ops, signers, slot, cpi=3 if i == 0 else 0)
        p = state[v.portfolio].data
        debt = max(0, -int.from_bytes(p[164:180], "little", signed=True))
        if debt:
            assert opening.value(p, 148) == 0 and opening.value(p, 8980) == debt
            assert int.from_bytes(p[8932:8948], "little", signed=True) == -debt
            assert v.read(state[v.market], 973) == 1 and state[v.market].data[1053] == 1
        ix = distress.crank(v)
        accepted = name != "capacity"
        out = suite.run((name, "liquidate"), state, [ix], [v.signer], slot, success=accepted)
        if not accepted:
            continue
        distress.verify(v, name, state, out)
        together = suite.run((name, "atomic"), before, [*ops, ix], [v.signer], slot)
        assert all(together[k] == out[k] for k in out if k != v.PAYER)
        if name in ("full-long", "full-short"):
            closing.exits(v, suite, name, out)
        if name.startswith("partial-") or name == "drain":
            closing.partial(v, suite, name, out)


def main():
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--no-outline", action="store_true")
    args, sys.argv[1:] = parser.parse_known_args()
    v, reference_only = environment()
    if (args.emit or args.no_outline) and reference_only:
        parser.error("select a candidate build to emit or disable outlining")
    marks.v = trading.positions.v = v
    suite = Transcript(v, lambda: recipe(outline=not args.no_outline), reference_only)
    digest = sha256(suite.image).hexdigest()
    print("Economic cycle", len(suite.image), digest, flush=True)
    if not reference_only:
        assert digest == (UNSHARED if args.no_outline else IMAGE)
    public = (
        ("mixed trading", (trading.profiles, trading.observer), trading.RUST),
        ("multi-leg reduction", (bridge,), BRIDGE),
        ("backed payouts", (positive,), CLAIMS),
        ("liquidation", (losses,), LOSSES),
        ("asset and market recovery", (recovery.asset_recovery, recovery.market_recovery), recovery.RUST),
        ("manual settlement", (manual,), settlement.RUST_TRANSCRIPT),
        ("external and paired observations", (feeds,), observations.REFERENCE),
        ("two live positions", (multi.histories,), multi.RUST),
        ("mixed PnL and funding", (mixed.histories,), mixed.RUST),
        ("subsequent mixed liquidations", (followup.histories,), followup.RUST),
        ("three observations", (many.histories,), many.RUST),
        ("four to fourteen observations", (variable.histories,), variable.RUST),
        ("market and asset authority", (next_tags.histories,), next_tags.RUST),
        ("secondary mint", (extra_tag.histories,), extra_tag.RUST),
        ("peer exits", (peer_exit.exits,), peer_exit.RUST),
        ("forced exits and recovery barriers", (recover_exit.exits,), recover_exit.RUST),
        ("fee policies", (fees.policies,), fees.RUST),
        ("owner portfolio closure", (portfolio_close.histories,), portfolio_close.RUST),
    )
    historical = (
        ("historical active", (active.histories, active.distressed), active.RUST_TRANSCRIPT),
        ("historical boundaries", (active.boundaries,), active.BOUNDARIES),
    )

    def replay(series, commits, rollbacks):
        totals = [0, 0]
        for label, cases, expected in series:
            suite.counts.clear()
            suite.digest = sha256()
            for run in cases:
                run(v, suite)
            print(label, end=" ")
            suite.finish(expected, reference_only)
            if reference_only:
                assert suite.digest.hexdigest() == expected
            totals[0] += suite.counts["commit"]
            totals[1] += suite.counts["rollback"]
        assert totals == [commits, rollbacks]

    replay(public, 1800, 956)
    if suite.compare:
        for outcome in ("commit", "rollback"):
            print("CU for public histories", outcome,
                  {k: suite.meter[outcome, k] for k in ("count", "candidate", "rust", "cheaper")})
    # Historical snapshots never supply state to the public series.
    replay(historical, 263, 18)
    limits.budget(v, suite)
    if not reference_only:
        trading.guards(v, suite.image)
        active.controls(v, suite.image, checks_backing_on_push=True)
        if args.emit:
            with args.emit.open("xb") as out:
                out.write(suite.image)


if __name__ == "__main__":
    main()
