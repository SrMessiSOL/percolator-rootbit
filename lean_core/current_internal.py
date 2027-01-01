"""Never.RecordsFollowTheVault for successful internal steps 13, 15 and 17.

Assume correct ABI, owned records, distinct accounts and disjoint storage,
checked source and tail primitives, and no outside effects. For 13 and 17
use the matched row and wide arithmetic models of source_search/source_claim.
For 15 take the unique selected market, sane header sums, unchanged other
rows, correct terminal reduction and the current-position consequences of
Takeover. Losses after applying gains and payable gains are zero, and the
fee is within the loser's lock. These callback and traversal premises, whole-history reachability,
compilation and execution are outside the claim. No selector other than
13, 15 and 17 is discharged by this module.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_signers import footprint
from history_trades import frame
from rootbit_observations import observations
import source_claim as claim
from source_market import fits
from source_offer import PINS
import source_search as search
from source_walk_close import Fragment

ZERO = z.IntVal(0)
MARKET = {"pool": 360, "cross": 368, "rewards": 400, "buffer": 392}
PORTFOLIO = {"capital": 104, "locked": 112}


def settlement(project, tag, source):
    label = "Never 5 internal " + str(tag)
    if tag == 13:
        market = "market"
        scan, correct, *_ = search.scan(search.split(source)[1])
        prove(label + " matched slot", scan, correct)
        search.floor_bounds()
        p = search.Indexed(source)
        t = search.contract(p)
        domain = z.And(t["domain"], p.ok)
        prove(label + " checked release", domain, z.And(t["operands"], t["header"], t["money"]))
        pay = p.original[88]
        final = cross = buffer = reward = ZERO

        def scalar(value):
            return value
    else:
        market = claim.M
        claim.bounds()
        p = claim.Claim(source)
        allowed, effects, product, ratio = claim.promises(p)
        wide, quotient = z.Ints("wide divided")

        def scalar(value):
            return claim.linear(z.simplify(z.substitute(value, (ratio, quotient), (product, wide))))

        domain = z.And(*p.domain, wide >= 0, wide <= MAX**2, quotient >= 0, quotient <= MAX**2,
                       scalar(p.ok))
        prove(label + " claim frame and DEX", domain,
              scalar(z.And(allowed, effects["Frame"], *p.safe)))

        def present(at):
            return z.If(z.Or(*(p.before[market, at+i, 8] != 0 for i in (0, 8, 16, 24))), 1, 0)

        pay = scalar(p.env["pay"])
        final = z.If(p.before[market, 376, 8] == p.leg[64, 8], 1, 0)
        cross, buffer, reward = present(112), present(144), present(80)

    dex, vault = z.Ints("watched_dex watched_vault_balance")
    accepted = z.And(domain, fits(dex, 32), words(vault))

    # Select both keys for mine. The clear needs no premise that the two
    # DEX fields agree. The lock release preserves each record separately.
    def owed(state):
        def by(role, at, fields):
            return z.If(state[role, at, 32] == dex,
                        z.Sum([scalar(state[role, n, 8]) for n in fields.values()]), 0)
        return by("portfolio", 8, PORTFOLIO) + by(market, 16, MARKET)

    def balances(state):
        return {"balances.vault": vault,
                **{"balances."+k: scalar(state["portfolio", at, 8]) for k, at in PORTFOLIO.items()},
                **{"balances."+k: scalar(state[market, at, 8]) for k, at in MARKET.items()}}

    key = p.meta["portfolio"]["key"]
    prove(label + " Nodup and owedByAll", accepted, z.And(
          key != p.meta[market]["key"], owed(p.after) + vault <= owed(p.before) + vault))
    return observations(project, "internal_settle", 2, {
        "tag": p.ix[0, 1], "balances.key": key, "pay": pay, "final_claim": final,
        "cross_key": cross, "reward_key": reward, "buffer_key": buffer, **balances(p.before)},
        balances(p.after), None, accepted, label)


def book(lines):
    # Re-evaluate the actual two collection stages and the gain payout.
    # The two losses (269/321) and the paid gain (357) are zero because
    # Takeover requires up-to-date portfolios.
    pool, cross, rewards, buffer, lent, owed, gain = z.Ints("pool cross rewards buffer lent owed gain")
    x, y, side, qty, valueA, valueB = z.Ints("first second side qty valueA valueB")
    domain = z.And(words(pool, cross, rewards, buffer, lent, owed, gain, x, y, qty, valueA, valueB),
                   z.Or(side == 0, side == 1))
    b = Fragment(lines[1770:1776] + lines[1784:1812] + lines[1818:1846] +
                 lines[1949:1955] + lines[1963:1991] + lines[1997:2025] +
                 lines[2084:2114] + lines[2120:2136] + lines[2412:2415] +
                 lines[2430:2433] + lines[2448:2459] + lines[3154:3160] + lines[3166:3178] +
                 lines[3231:3237] + lines[3243:3255],
                 {"read_6": pool, "read_7": cross, "read_9": lent, "read_11": rewards,
                  163: qty, 186: side, 193: x, 200: y, 269: ZERO, 281: gain, 321: ZERO,
                  325: owed, 357: ZERO, 452: valueA, 458: valueB})
    prove("Never 5 takeover settlement and trading charges", domain, z.And(
        b.ok, b[364] == pool, b[361] == cross, b[464] == rewards,
        b[370] == x, b[371] == y, b[655] == 0, b[671] == 0,
        b[657] == 0, b[658] == 0, b[673] == 0, b[674] == 0))
    # No store to buffer (checked by history_trades.frame).
    return domain, (pool, cross, rewards, buffer), (b[364], b[361], b[464], buffer)


def takeover(project, source):
    require(sha256(source.encode("ascii")).hexdigest() == PINS[15][1], "unexpected offer body")
    frame(15, source)
    lines = [re.sub(r" else (103|107|108)$", " else 34", s.strip())
             .replace("step_fn2_", "").replace("step_", "") for s in source.splitlines()]
    for line, binding in {
        14: "require loser.exchange == dex.key else 32",
        15: "require taker.exchange == dex.key else 32",
        57: "require market.marker == 1347701581 else 32",
        58: "require market.exchange == dex.key else 32",
        863: "let read_6:u64 = market.realizedPool", 864: "let read_7:u64 = market.insurance",
        868: "let read_11:u64 = market.rewardAccrued",
        891: "let read_34:u64 = load64(taker, row_0 + 88)",
        912: "let read_41:u64 = load64(loser, row_1 + 88)",
        3571: "let carry_capT:u64 = calc721", 3575: "let carry_capL:u64 = calc715",
        3587: "market.realizedPool = calc364", 3588: "market.insurance = calc361",
        3592: "market.rewardAccrued = calc464",
        3602: "store64(tail(taker), tail_0 + 88, calc723)",
        3609: "store64(tail(loser), tail_1 + 88, calc717)",
        3610: "st_capT = carry_capT", 3614: "st_capL = carry_capL",
        3625: "var finishstate0:u64 = st_capT", 3629: "var finishstate4:u64 = st_capL",
    }.items():
        require(lines[line] == binding, "takeover store or input " + str(line))
    book_domain, old_pots, new_pots = book(lines)
    nominal, share, lockL, lockT, side, mmA, mmB = z.Ints(
        "nominal share lockL lockT side mmA mmB")
    fee = least(nominal, share)
    cap = z.And(words(nominal, share, lockL, lockT, mmA, mmB),
                share <= lockL, z.Or(side == 0, side == 1))
    d = Fragment(lines[1441:1453] + lines[1499:1505] + lines[1541:1547],
                 {175: nominal, 181: share, "read_41": lockL, "read_34": lockT, 186: side})
    # The preceding book proof leaves each post-fee lock untouched. Read
    # both reductions and their translation back from bid/ask to loser/taker.
    a = Fragment(lines[2914:2932] + lines[3058:3076] + lines[3136:3142] +
                 lines[3148:3154] + lines[3160:3166] + lines[3213:3219] +
                 lines[3225:3231] + lines[3237:3243],
                 {186: side, 193: d[193], 200: d[200], 370: d[193], 371: d[200],
                  578: mmA, 618: mmB})
    prove("Never 5 takeover released balances", cap, z.And(
        d.ok, a.ok, d[183] == fee, a[670] + a[672] + fee == lockL,
        a[654] + a[656] == lockT, a[670] <= a[668], a[654] <= a[652]))

    # Universal cut at the release balances above, before the two top-ups.
    keptL, keptT, mmL, mmT, cashL, cashT = z.Ints("keptL keptT mmL mmT cashL cashT")
    relL, relT = lockL - fee - keptL, lockT - keptT
    c = Fragment(lines[3262:3264] + lines[3288:3296] + lines[3301:3309] +
                 lines[3333:3341] + lines[3346:3372] + lines[3378:3402] + lines[3408:3414],
                 {183: fee, "st_capL": cashL, "st_capT": cashT, 652: mmT, 654: keptT,
                  655: ZERO, 656: relT, 657: ZERO, 658: ZERO, 668: mmL, 670: keptL,
                  671: ZERO, 672: relL, 673: ZERO, 674: ZERO})
    otherL, otherT, vault = z.Ints("otherL otherT vault")
    keys = z.Ints("loser_key taker_key market_key")
    accepted = z.And(book_domain, cap, c.ok, keptL <= mmL, keptT <= mmT,
        words(keptL, keptT, mmL, mmT, cashL, cashT, relL, relT, otherL, otherT, vault,
              otherL + lockL, otherT + lockT, otherL + c[717], otherT + c[723]),
        *(fits(key, 32) for key in keys), z.Distinct(*keys))
    # Only the selected market can be written in the ordered pass.
    # Include the entire two portfolios, counting every other lock once.
    def balances(l, ll, t, tl, pots):
        return {"balances.capL": l, "balances.lockL": ll + otherL,
                "balances.capT": t, "balances.lockT": tl + otherT,
                **{"balances."+k: v for k, v in zip(MARKET, pots, strict=True)}}

    old = balances(cashL, lockL, cashT, lockT, old_pots)
    new = balances(c[715], c[717], c[721], c[723], new_pots)
    # The guards for all three roles bind the same DEX. For another
    # DEX the same Nodup list contributes zero on both sides.
    watched, exchange = z.Ints("watched_dex selected_dex")
    def total(values):
        return z.If(watched == exchange, z.Sum(list(values.values())), 0)
    prove("Never 5 takeover owedByAll", accepted,
          total(new) + vault <= total(old) + vault)
    return observations(project, "internal_takeover", 2,
        {**old, "balances.key": keys[0], "balances.vault": vault,
         "fee": d[183], "releaseL": relL, "releaseT": relT, "topL": c[714], "topT": c[720]},
        {**new, "balances.vault": vault}, None, accepted, "Never 5 takeover")


def verify(project, history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build, (project/"program.elf").read_bytes())
    require(build["compiler"] == CURRENT_COMPILER and build["reference"] == UPSTREAM,
            "unexpected Core project")
    contracts, cases = [], {}
    for tag, mine in ((13, ["market", "portfolio"]), (15, ["loser", "market", "taker"]),
                      (17, ["portfolio", "resolution"])):
        key = str(tag)
        row, item = rows[key], history["selectors"][key]
        path = project/row["output"]
        require(path.parent == project and tag in build["generated"] and
                row["generated"] and not row["linked_only"], "missing selector " + key)
        data = path.read_bytes()
        digest = sha256(data).hexdigest()
        require(digest == row["source_sha256"] == build["bindings"][key]["source"] ==
                item["source_sha256"], "unbound selector " + key)
        source = data.decode("ascii")
        # No transfer or primitive can touch the watched vault. No other
        # role is written and record membership fields are preserved.
        writes = footprint(tag, source)
        require(writes["direct_data_writes"] == mine and not writes["primitives"]
                and not item["closed"] and not item["external_calls"], "internal frame " + key)
        for ranges, link in ((item["market_write_ranges"], 16), (item["portfolio_write_ranges"], 8)):
            require(all(start >= 4 and (end <= link or start >= link + 32)
                        for _, start, end in ranges), "record identity " + key)
        contract = takeover(project, source) if tag == 15 else settlement(project, tag, source)
        contracts.append(contract)
        cases[key] = dict(source_sha256=digest, mine=mine, external_calls=0)
    return dict(target="Never.RecordsFollowTheVault", scope=__doc__, selectors=cases,
                contracts=contracts, history_proved=False, formal_equivalence=False)
