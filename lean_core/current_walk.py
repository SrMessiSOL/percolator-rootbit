"""Current Portfolio calls. Op 10 uses the two visit contracts of source_walk.
Check its free capital after paying all debts and filling locks. For Op 12, check the emitted close branch against Portfolio 8, 11–14.

One successful second visit, conditional on the upstream settlement and
conversion results, valid loaded records, and the walk and arithmetic model.
The survivor check is the local postcondition used by CloseThin.NoFreeRide.
It does not establish the existence of the two calls from every reached state.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from backing_invariants import MAX, least, prove, require, words
from source_walk_close import Fragment, conservation, purse
from source_thin_lock import margin_bounds
import source_walk as walk

REFERENCE = "be20f92b596b5ed8779714cc9aa4f4eb62838234"


def writes(lines):
    """Read the actual destination and branch joins, independent of SSA numbering."""
    start, = [i for i, line in enumerate(lines) if line.startswith("market.pool = ")]
    _, fields = walk.layout(lines[6], "account books remaining group 253 market owned ")
    for name, offset in (("status", 4), ("long_oi", 320), ("short_oi", 328),
                         ("long_raw", 336), ("short_raw", 344), ("legs", 352),
                         ("pool", 360), ("insurance", 368), ("gains", 376),
                         ("lent", 384), ("buffer", 392), ("wind_down_slot", 456)):
        require(fields[name] == (offset, 1 if name == "status" else 8), "market layout " + name)
    end = lines.index("spare = next_c", start)
    body = iter(lines[start:end + 2])
    found = {}

    def take(pattern, name=None):
        match = walk.match(pattern, next(body))
        if name:
            value = int(match[1])
            require(found.setdefault(name, value) == value, "asymmetric paired write")

    for field in ("pool", "insurance", "gains", "lent", "status", "wind_down_slot", "buffer", "legs"):
        pattern = r"u8\(calc(\d+)\)" if field == "status" else r"calc(\d+)"
        take(r"market\." + field + " = " + pattern, field)
    require(found["gains"] == 155, "unexpected totalPosPnl write")
    take("if calc1 == 1")
    for own, other, stop in (("long", "short", "else"), ("short", "long", "end")):
        for key, label in ((own+"_oi", "own"), (own+"_raw", "raw"), (other+"_oi", "other")):
            take(r"market\." + key + r" = calc(\d+)", label)
        take(stop)
    take(r"if calc(\d+) == 1", "clear")
    take(r"for calc(\d+) in 0\.\.12", "counter")
    take(r"store64\(tail\(portfolio\), offset \+ calc" + str(found["counter"]) + r" \* 8, 0\)")
    take("done")
    take("else")
    for at, key in zip(range(56, 96, 8), ("index", "unpaid", "mm", "im", "lock"), strict=True):
        take(r"store64\(tail\(portfolio\), offset \+ " + str(at) + r", calc(\d+)\)", key)
    for line in ("end", "free = next_a", "spare = next_c", "done"):
        take(line)
    require(next(body, None) is None, "extra writes")
    return start, found


def operation(lines, project):
    start, destinations = writes(lines)
    status, side, mark, now, last, age, limit, lock, unpaid, missing = z.Ints(
        "status side mark now last age threshold lock unpaid missing")
    params = {1:side, 7:status, 11:last, 12:age, 18:mark, 159:unpaid, 175:missing,
              182:lock, 193:limit, "walk_slot":now}
    valid = z.And(words(*params.values()), status < 256, side <= 2)
    young = z.And(mark > 0, now <= last + age)
    thin = z.And(side != 0, missing == 0, unpaid == 0, z.Or(lock == 0, lock < limit),
                 status == 0, young)
    broke = missing > 0
    attempt = z.Or(broke, thin)
    # These spans precede the changed Portfolio.close body. The names
    # coincide with the established settlement and threshold cut points.
    trigger = Fragment(lines[1398:1466], params)
    prove("12 thin decision operands", valid, z.And(*trigger.flags))
    prove("12 Thin and attempted closure", valid,
          z.And(trigger.ok, (trigger[212] == 1) == thin, trigger[215] == z.If(attempt, 0, 1)))
    active = Fragment(lines[717:721], {7:status})
    prove("12 status read", valid, z.And(active.ok, active[23] == z.If(status == 0, 1, 0)))
    units, since, index, had, own, opposite, other, buffer, legs, mm, im, insurance, pool, lent, free, closed, n = z.Ints(
        "units since index had own opposite other buffer legs mm im insurance pool lent free closed count")
    args = {2:units, 13:since, 25:index, 28:had, 31:own, 37:opposite, 39:other, 40:buffer, 41:legs,
            109:mm, 126:im, 170:insurance, 172:pool, 173:lent, 174:free, 248:closed, "spare":n}
    # calc248 is the successful contracts-down conversion. Model its
    # result symbolically and interpret every statement after it through
    # the branch joins, including the fallback to a non-closing visit.
    inputs = {**params, **args, 23:active[23], 215:z.If(attempt, 0, 1)}
    body = lines[1466:1609] + lines[1623:start]
    call = Fragment(body, inputs)
    require(len(call.stale) == 1, "expected one oracle guard")
    sane = z.And(valid, words(*args.values()), n < 8, had * 1000 <= MAX, closed <= had,
                 units <= own, z.Implies(status == 0, had == opposite),
                 z.Implies(broke, z.And(side != 0, lock == 0, unpaid == 0)),
                 z.Implies(side == 0, z.And(units == 0, lock == 0)),
                 z.Implies(side != 0, z.And(units != 0, legs > 0, status != 2)))
    prove("12 close flag operands", sane, z.And(*call.flags))
    oracle = z.Or(status == 1, z.And(status == 0, young))
    prove("12 ClosedAtAYoungPrice", sane, call.stale[0] == z.Implies(broke, oracle))
    success = z.And(sane, call.ok, call.stale[0])
    post = {k:call[i] for k, i in destinations.items() if k not in ("counter", "gains")}
    spent = z.And(thin, buffer + lock != 0)
    goes = z.Or(broke, spent)
    done = z.And(side == 0, unpaid == 0)
    taken = least(missing, buffer)
    returned = least(taken, lent)
    fresh = buffer - taken + z.If(spent, lock, 0)
    live = z.And(status == 0, fresh != 0)
    left = had - closed
    raw = own - units
    kept = z.If(left * 1000 < z.If(raw > other, raw, other), 0, left)
    prove("12 Goes, Done and HealthyKeepsItsLock", success, z.And(
          call.env["next_a"] == free, call.env["next_c"] == n + z.If(goes, 1, 0),
          post["clear"] == z.If(z.Or(goes, done), 1, 0),
          *(post[k] == z.If(goes, 0, x) for k, x in
            (("index", index), ("unpaid", unpaid), ("lock", lock), ("mm", mm), ("im", im)))))
    prove("12 MarketMoney after settlement", success, z.And(
          post["buffer"] == fresh, post["pool"] == pool + taken - returned,
          post["insurance"] == insurance + returned, post["lent"] == lent - returned))
    prove("12 OthersInTheMarket for either side", success, z.And(
          post["status"] == z.If(goes, z.If(live, 0, 1), status),
          post["wind_down_slot"] == z.If(z.And(goes, status == 0, fresh == 0), now, since),
          post["legs"] == legs - z.If(goes, 1, 0), post["raw"] == z.If(goes, raw, own),
          post["own"] == z.If(goes, z.If(live, kept, left), had),
          post["other"] == z.If(z.And(goes, live), kept, opposite)))
    # The only liquidation transition affecting Never 2d/2e is active
    # to winding at this slot. Include the no-close and resolved cases.
    from current_lifetime import transition
    transition(12, success, status, since, now, post["status"], post["wind_down_slot"])
    prove("12 surviving row retains its settled lock and index",success,
          z.Implies(post["clear"]==0,z.And(post["lock"]==lock,post["index"]==index)))
    from current_tallied import observe
    buffer_step = observe(project,12,success,buffer,post["buffer"],legs,post["legs"])
    survivor = z.And(success, status == 0, young, side != 0, post["clear"] == 0)
    prove("12 local CloseThin survivor alternative", survivor, z.Or(
          post["unpaid"] > 0, z.And(post["lock"] > 0, post["lock"] >= limit),
          post["buffer"] + post["lock"] == 0))
    # Contrast with the old wind-down and "do not spend" branches.
    fixture = z.And(success, status == 0, young, had == 2, closed == 1, units == 1000,
                    own == 2000, buffer == 3, legs == 2)
    walk.sat("12 boundary at exactly 1000 units", fixture, other == 1000, missing == 1,
             post["status"] == 0, post["own"] == 1, post["other"] == 1)
    walk.sat("12 old wind-down rule rejected", fixture, other == 1001, missing == 1,
             post["status"] == 0, post["own"] == 0, post["other"] == 0, post["raw"] > 0)
    walk.sat("12 old thin-position fallback rejected", fixture, other == 1001, thin, lock > 0,
             post["clear"] == 1, post["status"] == 0, post["buffer"] == buffer + lock)
    walk.sat("12 empty buffer starts wind-down", fixture, other == 1001, missing == 3,
             post["status"] == 1, post["own"] == 1, post["other"] == opposite, now != since)
    walk.sat("12 empty buffer, no debt, zero lock stays", survivor, buffer == 0, thin)

    from rootbit_observations import observations
    key = z.Int("closing_market_key")
    fields = {"pool":pool, "insurance":insurance, "lent":lent, "buffer":buffer}
    from current_trading import observe as projection
    interest = projection(project,"close_interest",3,
        dict(removed=units,contracts=closed,other_raw=other,live=z.If(live,1,0)),
        dict(raw=own,own=had,opposite=opposite,legs=legs),
        dict(raw=post["raw"],own=post["own"],opposite=post["other"],legs=post["legs"]),
        z.And(success,goes),"Portfolio.OthersInTheMarket (12)")
    return buffer_step, interest, observations(project, "market_money", 2,
        {"missing":missing, "forfeited":z.If(spent,lock,0), "balances.key":key,
         **{"balances."+k:v for k,v in fields.items()}},
        {"balances."+k:post[k] for k in fields}, None, z.And(success,key>=0,key<2**256),
        "Portfolio.MarketMoney (12)")


def refresh(project, inventory, build):
    from rootbit_observations import observations
    from rb import ir
    row = inventory["selectors"]["10"]
    raw = (project/"refresh.root").read_bytes()
    digest = sha256(raw).hexdigest()
    require(row["generated"] and row["output"] == "refresh.root"
            and row["source_sha256"] == build["bindings"]["10"]["source"] == digest,
            "refresh binding")
    source = raw.decode("ascii")
    require(ir.encode_typed(source)[0], "missing typed refresh")
    guards, tail = walk.parse(source, 10)
    domain, ok, allowed, free, total = walk.decision(10, guards)
    prove("10 capped debt admission", domain, ok == allowed)
    # The first visit collects releases and debt. The second visit fills
    # the additional locks in order. The induction step is walk.accounting.
    spare = walk.excess(free, least(total,MAX))
    need, key, capital = z.Ints("lock_shortfall portfolio_key old_capital")
    # A sum across positions may be larger than any single word.
    premises = z.And(domain,ok,need>=0,words(capital),capital<=free,key>=0,key<2**256)
    final = walk.excess(spare,need)
    capped = least(need,MAX)
    prove("10 natural shortfall", premises, z.And(
        final == walk.excess(walk.excess(free,total),need),
        final == walk.excess(spare,capped)))
    outputs = {}
    rows, valid, representable, same = walk.terminal(tail,outputs=outputs)
    prove("10 terminal sums and checked addition", rows, valid == representable)
    prove("10 terminal sums and capital", z.And(rows,valid), same)
    # The terminal store reads the carried spare, after all lock fills.
    accepted = z.And(premises,rows,valid,z.Int("spare")==final)
    contract = observations(project, "refresh_capital", 2,
        {"free":free, "debt":total, "need":capped, "balances.key":key, "balances.capital":capital},
        {"balances.capital":outputs["capital"]}, None, accepted, "Portfolio.LocksAreSeparate (10)")
    return digest, contract


def main(lean, project, out):
    sys.path.insert(0, str(Path(os.environ["ROOTBIT_HOME"]).resolve()))
    from rb import ir
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())
    files = json.loads((project/"upstream.json").read_bytes())["files"]
    git = ["git", "-C", str(lean)]
    require(subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
            == build["reference"] == REFERENCE, "Core revision")
    require(build["complete"] is True and build["manual"] == [] and len(build["generated"]) == 24
            and sha256((project/"program.elf").read_bytes()).hexdigest() == build["elf_sha256"],
            "unbound CLI image")
    reviewed = {}

    def read(path, normalized=False):
        source = (lean/path).read_bytes()
        require(source == subprocess.check_output(git + ["show", "HEAD:" + path]), path)
        reviewed[path] = sha256(source).hexdigest()
        if normalized:
            data = (project/"normalized"/path).read_bytes()
            require(files[path]["original"] == reviewed[path]
                    and files[path]["normalized"] == sha256(data).hexdigest(), path)
            return data.decode()
        return source.decode()

    for name in ("Portfolio", "CloseThin", "Positions"):
        read("Percolator/Core/Audit/" + name + ".lean")
    module, = [m for m in json.loads((HERE/"port-walk.json").read_bytes())["modules"]
               if m["instance"] == "closeBroken"]
    handler = read(module["handler"], True)
    support = {k:read(path, True) for k, path in module["support"].items()}
    packed = json.dumps(support, ensure_ascii=False, sort_keys=True).encode()
    row = inventory["selectors"]["12"]
    raw = (project/module["output"]).read_bytes()
    digest = sha256(raw).hexdigest()
    require(row["generated"] is True and row["output"] == module["output"]
            and row["handler_sha256"] == sha256(handler.encode()).hexdigest()
            and row["support_sha256"] == sha256(packed).hexdigest()
            and digest == row["source_sha256"] == build["bindings"]["12"]["source"],
            "unbound current walk")
    source = raw.decode()
    require(ir.encode_typed(source)[0], "missing typed walk")
    walk.lookup()
    walk.accounting()
    guards, tail = walk.parse(source, 12, count_closes=True)
    require(guards == ["require free <= debt else 116"], "unexpected admission")
    domain, ok, allowed, _, _ = walk.decision(12, guards, count_closes=True)
    prove("12 capped-debt comparison", domain, ok == allowed)
    rows, valid, representable, same = walk.terminal(tail, count_closes=True)
    prove("12 terminal sums and checked addition", rows, valid == representable)
    prove("12 terminal sums and zero capital", z.And(rows, valid), same)
    lines = [""] + [s.strip() for s in source.splitlines()]
    purse(lines)
    margin_bounds(lines)
    buffer_step, interest, close_contract = operation(lines, project)
    refresh_digest, refresh_contract = refresh(project, inventory, build)
    conservation()
    report = dict(reference=REFERENCE, reviewed=reviewed, compiler=build["compiler"],
                  elf_sha256=build["elf_sha256"], source_sha256={"10":refresh_digest,"12":digest}, selectors=[10,12],
                  buffer_step=buffer_step,interest=interest,contracts={"10":refresh_contract,"12":close_contract},
                  status="conditional", formal_equivalence=False, scope=__doc__,
                  assumptions=["Correct ordered visits, clock and record layout",
                               "Refresh callbacks as in source_walk, including the lock fills",
                               "Settlement, gains, debts, locks and contract conversions as in the audit",
                               "Active sides have equal contracts, 1000 times contracts fits UInt64",
                               "Broke positions are directional with zero lock and no unpaid gains",
                               "Checked success and stable records during the visit"],
                  excludes=["Reachability, complete NoFreeRide, arbitrary CPIs, compilation and runtime"])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n")
    print("Current Portfolio conditional checks", refresh_digest, digest)
    from current_contracts import collect
    collect(project,lean)


if __name__ == "__main__":
    require(__debug__ and len(sys.argv) == 4, "expected Lean checkout, project and report")
    main(*map(Path, sys.argv[1:]))
