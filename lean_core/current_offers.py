"""Native Rootbit observations for Core 11, 13, 15 and 23.

ClearPosition uses the successful matched row of source_search, including
its checked-arithmetic and quotient assumptions. For the three OfferCalls
project the emitted party checks, header stores and ordered market scan.
Assume distinct roles, valid declared layouts, stable input and tail bounds,
successful callbacks and an Op 23 matcher preserving portfolios and markets.
The observations cover selected fields of successful calls. They exclude
whole-call admission, fill economics, external calls, compilation and history.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import require
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from rootbit_observations import observations
from source_market import CheckedSource
import source_offer
import source_search


def clear(project, source):
    # The same forward scan, first-match and wide quotient obligations run
    # in current_source before this check. Observe the resulting stores.
    p = source_search.Indexed(source)
    conditions = source_search.contract(p)
    fields = {"capital": 104, "locked": 112, "maintenance": 120, "initial": 128}
    selected = {"units": 48, "gain": 64, "row_mm": 72, "row_im": 80, "row_lock": 88}

    def values(data, leg):
        return {**{"balances."+k: data["portfolio", at, 8] for k, at in fields.items()},
                **{"balances."+k: leg[at] for k, at in selected.items()}}

    # Account keys are little-endian in the selected row. Keep the
    # quotient cut used by the source proof for the contracts held.
    market = p.before
    args = {"tag":p.ix[0,1],"market_rent":p.meta["market"]["lamports"],
            "portfolio_rent":p.meta["portfolio"]["lamports"],"portfolio_size":p.length,
            "portfolio_marker":market["portfolio",0,4],"market_marker":market["market",0,4],
            "status":market["market",4,1],"side":p.side,"entry_index":p.original[56],
            "market_key":p.meta["market"]["key"],"cut":p.quotient,
            "selected_key":sum(p.original[16+8*i]*2**(64*i) for i in range(4))}
    for i,name in enumerate(("long_index","short_index","long_oi","short_oi",
                             "long_raw","short_raw","legs")):
        args[name] = market["market",304+8*i,8]
    return observations(project, "clear_lock", 9,
        {**args,"balances.key": p.meta["portfolio"]["key"], "released": p.original[88],
         **values(p.before, p.original)}, values(p.after, p.row), None,
        z.And(conditions["domain"], p.ok), "ClearPosition.MyMoneyIsFree",
        admission=(conditions["domain"],p.ok))


def ordered(project, tag, lines):
    # An arbitrary iteration of the first pass. Lift the incoming cursor to
    # a word input and expose its only assignment as the next cursor.
    group = "takeover_books" if tag == 15 else "trade_books"
    start = lines.index("for market_index in 0..len("+group+")")
    require([s for s in lines if "last_id" in s] == [
        "var last_id:u64 = 0", "require market.number > last_id else 35",
        "last_id = market.number"], "unexpected market cursor")
    prefix = f"account {group} remaining group 16 market owned "
    layout, = [s[len(prefix):].split() for s in lines if s.startswith(prefix)]
    guards = lines[start+1:start+4]
    step = lines[start+4].replace("last_id = ", "let next_id:u64 = ")
    # Only the first 48 bytes are visible to the selected checks.
    p = CheckedSource("\n".join([lines[0], lines[1], "input last_id:u64",
        "account dex", "account market owned "+" ".join(layout[:6]),
        *guards, step, "log64(0, 0, 0, 0, 0)", "accept"]))
    require(p.refs["market.number"] == ("market", 8, 8) and
            p.refs["market.exchange"] == ("market", 16, 32), "market scan offsets")
    fields = {"balances.dex": p.before["market", 16, 32],
              "balances.number": p.before["market", 8, 8]}
    return observations(project, "offer_order", 4,
        {"exchange": p.meta["dex"]["key"], "balances.key": p.meta["market"]["key"],
         "balances.previous": p.ix[0, 8], **fields},
        {"balances.previous": p.env["next_id"], **fields}, None,
        z.And(*p.domain, p.ok), f"Offer {tag} ordered market step")


def parties(project, tag, source):
    source_offer.shape(tag, source)
    lines = [s.strip() for s in source.splitlines()]
    pair = ("taker", "loser") if tag == 15 else ("bid", "ask")
    signers = {11: ("buyer", "seller"), 15: ("owner",), 23: ("buyer",)}[tag]
    # Slice the actual fixed-role prefix through the last holder check.
    # Portfolio sizes are part of the loader domain and checked in shape().
    roles = {"dex", *pair, *signers}
    declarations = [s for s in lines if s.startswith("account ") and s.split()[1] in roles]
    start = lines.index(f"require tag == {tag} else 50")
    stop = lines.index(f"require {pair[len(signers)-1]}.holder == {signers[-1]}.key else 51")
    guards = [s for s in lines[start:stop+1] if not s.startswith("require data_len(")]
    p = CheckedSource("\n".join([*lines[:3], *declarations, *guards,
                                 "log64(0, 0, 0, 0, 0)", "accept"]))
    require(set(p.meta) == roles and all((a, ("signer",), 0) in p.roles for a in signers)
            and all((a, ("mut", "owned", "prefix"), 136) in p.roles for a in pair),
            "offer fixed roles")
    # Abstract every computed header RHS by an arbitrary word. The actual
    # destinations determine which fields survive. No tail store may
    # address the prefix and no authority is inferred from the field names.
    for line in lines:
        if line.startswith("store"):
            require(any(line.startswith(f"store64(tail({a}), ") for a in pair),
                    "unexpected direct store "+line)
        match = re.fullmatch(r"(\w+)\.(\w+) = .+", line)
        if match and match[1] in pair:
            loc = p.refs[match[1]+"."+match[2]]
            p.store(loc, p.symbol("written_"+match[1]+"_"+match[2], loc[2]))
    require(p.written == {(a, at, 8) for a in pair for at in (104, 112, 120, 128)},
            "unexpected portfolio header writes")
    domain = z.And(*p.domain, p.ok, z.Distinct(*(r["key"] for r in p.meta.values())))
    results = {}
    for i, authority in enumerate(signers):
        party = pair[i]

        def balances(data):
            return {"balances."+prefix+name: data[account, off, width]
                    for account, prefix in ((party, ""), (pair[1-i], "peer_"))
                    for name, off, width in (("flag", 4, 4), ("dex", 8, 32),
                                             ("trader", 40, 32), ("matcher", 72, 32))}

        contract = observations(project, "offer_parties", 12,
            {"exchange": p.meta["dex"]["key"], "balances.key": p.meta[party]["key"],
             "authority.key": p.meta[authority]["key"], **balances(p.before)},
            balances(p.after), "authority", domain, f"Offer {tag} {party} authorization and OnlySums")
        results["contract" if not i else "seller_contract"] = contract
    results["market_order"] = ordered(project, tag, lines)
    return results


def verify(project):
    meta = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(meta, (project/"program.elf").read_bytes())
    require(meta["reference"] == UPSTREAM and meta["compiler"] == CURRENT_COMPILER, "offer build")
    report = {}
    for tag in (11, 13, 15, 23):
        key = str(tag)
        row = rows[key]
        if tag == 13:
            entry, name = "ClearPosition.clearEntry", "clear_position.root"
        else:
            module, pin = source_offer.PINS[tag]
            entry, name = module+".entry", module.lower()+".root"
            require(row["source_sha256"] == pin, "unreviewed offer "+key)
        raw = (project/name).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["entry"] == entry and row["output"] == name and tag in meta["generated"]
                and row["generated"] and not row["linked_only"]
                and digest == row["source_sha256"] == meta["bindings"][key]["source"],
                "unbound offer/clear source "+key)
        source = raw.decode("utf8")
        checked = dict(contract=clear(project, source)) if tag == 13 else parties(project, tag, source)
        report[key] = dict(source_sha256=digest, **checked)
    return dict(scope=__doc__, selectors=report, formal_equivalence=False)
