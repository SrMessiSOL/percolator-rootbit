"""Never 2a-2e on arbitrary finite paths of the checked record model.

For one DEX and address, keep the current market number or zero when absent.
One byte represents any byte outside OnlyMarketCounters. Protect all such
bytes in the decoded IR. The same-number case then has no close/reopen.
Clock induction starts at an arbitrary active occurrence, not at creation.
The model assumes declared size and owner checks, disjoint account slices,
successful step semantics of current_walk (12), a monotone clock, atomic
rollback, no loss of existing DEX lamports and no external Core data writes.
It does not implement EntryStep, prove the callback assumptions, or prove
compilation or the entire history theorem for the executable.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import TAGS, UPSTREAM
from current_records import typed
from current_resolve import Resolve
from rootbit_observations import observations
from source_close import Close
from source_market import CheckedSource, fits


PROMISES = ("RulesNeverChange", "ADexStays", "NumbersAreNew",
            "AMarketStaysUntilItHasEnded", "AMarketDoesNotEndInAMoment")


def transition(tag, domain, status, wind, now, after, since):
    # Used directly on the generated outputs, including the second visit
    # of closeBroken. Do not assume that a liquidation actually winds down.
    stable = z.And(after == status, since == wind)
    begin = z.And(status == 0, after == 1, since == now)
    settle = z.And(status == 1, wind < now, after == 2, since == wind)
    permitted = {12:z.Or(stable,begin),14:begin,16:settle}[tag]
    prove("Never 2d/e emitted stage "+str(tag),domain,permitted)


def frames(cases,records,never):
    # The counter list is read from the audit rather than inferred from writes.
    body = never.split("def OnlyMarketCounters ",1)[1].split("}",1)[0]
    counters = set(re.findall(r"(\w+)\s*:=\s*b\.",body))
    schema = records.split('svm_struct Market marker "MKTP"',1)[1].split("svm_struct",1)[0]
    widths = {"u8":1,"u16":2,"u32":4,"u64":8,"pubkey":32}
    layout = {name:range(int(at),int(at)+widths[kind]) for name,kind,at in
              re.findall(r"\|\s*(\w+)\s*:\s*(\w+)\s*@\s*(\d+)",schema)}
    all_bytes = {i for region in layout.values() for i in region}
    require(all_bytes == set(range(4,472)) and counters <= layout.keys() and
            {"status","windDownSlot"} <= counters and
            not counters.intersection({"dex","marketId","oracleAuth","maxFrontBps","minBankruptcyBufferBps"}),
            "unexpected audit layout")
    fixed = set(range(472)) - {i for k in counters for i in layout[k]}
    require(fixed == set(range(4)) | set(range(6,280)) | set(range(464,472)), "rule frame")

    def addresses(spans):
        return {i for _,a,b in spans for i in range(a,b)}

    require(sorted(map(int,cases)) == TAGS, "missing operation")
    for key,case in cases.items():
        tag = int(key)
        dex = addresses(case["dex_write_ranges"])
        market = addresses(case["market_write_ranges"])
        portfolio = addresses(case["portfolio_write_ranges"])
        require(dex == {0:set(range(80)),2:set(range(72,80))}.get(tag,set()),
                ("DEX frame",tag,dex))
        if tag != 2:
            require(not market.intersection(fixed), ("rule mutation",tag))
            require((4 in market) == (tag in (12,14,16)), ("stage writers",tag))
            require(market.intersection(range(456,464)) ==
                    (set(range(456,464)) if tag in (12,14) else set()), ("wind writers",tag))
        require(tag == 5 or not portfolio.intersection(range(8,40)), ("portfolio DEX",tag))
        require(tag == 5 or not portfolio.intersection(range(4)), ("portfolio marker",tag))
        require(case["closed"] == {19:["portfolio"],26:["market"],27:["portfolio"]}.get(tag,[]),
                ("unexpected removal",tag))
    return sorted(set(layout)-counters)


def dex_record(project,p):
    # Initialization requires a blank marker and sets next_id=1. For an
    # existing nonempty DEX only CreateMarket can touch bytes 72..79.
    domain = z.And(*p.domain)
    def dex(data):
        return {"balances.header":data["dex",0,4]+2**32*data["dex",4,4],
                "balances.quote":data["dex",8,32],"balances.vault":data["dex",40,32],
                "balances.next_id":data["dex",72,8]}
    permitted = z.And(domain,p.before["dex",72,8] < MAX)
    variants = []
    for flag,data,scope in ((0,p.before,domain),(1,p.after,permitted)):
        variants.append(observations(project,"dex_stays",4,
            {**dex(p.before),"balances.key":p.meta["dex"]["key"],"opens":z.IntVal(flag)},
            dex(data),None,scope,"Never DEX opens="+str(flag)))
    return variants


def identity(project):
    # The rank I < next holds on every created market. Recheck the base
    # and preservation for a watched address even when there is no market
    # at that address or another DEX reuses it. Allocation elsewhere still
    # increments this DEX's counter. Events 0..3 cover arbitrary histories.
    n, current, watched, k = z.Ints("counter current_id watched address")
    rule, snapshot, fresh, event = z.Ints("rule snapshot fresh event")
    valid = z.And(words(n,current,watched),fits(k,32),fits(rule,1),fits(snapshot,1),fits(fresh,1))
    def invariant(counter,number,value):
        return z.And(watched > 0, watched < counter, number < counter,
                     z.Implies(number==watched,value==snapshot))
    prove("Never 2a start at any live market",
          z.And(valid,current==watched,current>0,current<n,rule==snapshot),
          invariant(n,current,rule))
    allocate = z.Or(event==1,event==2)
    step = z.And(valid,invariant(n,current,rule),event>=0,event<=3,
                 z.Implies(allocate,n<MAX),z.Implies(event==1,current==0),
                 z.Implies(event==3,current!=0))
    after_n = z.If(allocate,n+1,n)
    after_id = z.If(event==1,n,z.If(event==3,0,current))
    after_rule = z.If(event==1,fresh,z.If(event==3,0,rule))
    prove("Never 2a-c arbitrary prefix",step,z.And(
        invariant(after_n,after_id,after_rule),after_n>=n,
        z.Implies(after_id==watched,z.And(current==watched,rule==after_rule))))
    prove("Never 2c same address reused",z.And(step,event==1),
          z.And(after_id>watched,after_id>=n,after_id<after_n))
    return observations(project,"market_identity",3,
        {"balances.key":k,"balances.number":current,"balances.next_id":n,"balances.rule":rule,
         "watched":watched,"snapshot":snapshot,"new_rule":fresh,"event":event},
        {"balances.number":after_id,"balances.next_id":after_n,"balances.rule":after_rule},
        None,step,"Never 2a-c arbitrary prefix")


def clock(project):
    # An equal market number at both endpoints implies continuity by 2a-c.
    # No bound on the number of intervening calls or slots is used.
    origin, now, slot, stage, since, new, key = z.Ints("origin now slot stage since new_stage key")
    def invariant(t,s,w):
        return z.And(origin<=t,s>=0,s<=2,z.Implies(s==1,w>=origin),z.Implies(s==2,t>origin))
    valid = z.And(words(origin,slot,now,since),fits(key,32))
    prove("Never 2e active base",valid,invariant(origin,0,since))
    change = z.And(stage==0,new==1)
    settle = z.And(stage==1,new==2,since<now)
    step = z.And(valid,invariant(slot,stage,since),slot<=now,z.Or(new==stage,change,settle))
    wind = z.If(change,now,since)
    prove("Never 2d-e arbitrary prefix",step,z.And(stage<=new,invariant(now,new,wind)))
    prove("Never 2e later slot",z.And(step,new==2),origin<now)
    return observations(project,"market_clock",4,
        {"origin":origin,"now":now,"next_stage":new,"balances.key":key,"balances.stage":stage,
         "balances.since":since,"balances.slot":slot},
        {"balances.stage":new,"balances.since":wind,"balances.slot":now},
        None,step,"Never 2d-e arbitrary prefix")


def verify(project,lean,history):
    audit = (lean/"Percolator/Core/Audit/Never.lean").read_text()
    require(all("def "+n+" : Prop" in audit for n in PROMISES), "missing Never promise")
    fixed = frames(history["selectors"],(lean/"Percolator/Records.lean").read_text(),audit)
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    def source(tag):
        key = str(tag)
        raw = (project/inventory[key]["output"]).read_bytes()
        require(sha256(raw).hexdigest()==history["selectors"][key]["source_sha256"],"binding "+key)
        return raw.decode("ascii")
    # Initial constructors, including the loaded DEX and the market's blank
    # marker, are checked by current_genesis, current_create and current_records.
    p = CheckedSource(source(2))
    contracts = dex_record(project,p)
    wind = CheckedSource(source(14))
    resolved = Resolve(source(16))
    for tag,obj in ((14,wind),(16,resolved)):
        transition(tag,z.And(*obj.domain,obj.ok),obj.before["market",4,1],
                   obj.before["market",456,8],obj.clock,obj.after["market",4,1],
                   obj.after["market",456,8])
    close = Close(source(26))
    domain = typed(close,26,[("market",("mut","owned"),472),("destination",("mut",),0)])
    amounts = {"legs":352,"gains":376,"pool":360,"cross":368,"buffer":392,"rewards":400}
    before = {key:close.before["market",at,8] for key,at in amounts.items()}
    before.update({"balances.key":close.meta["market"]["key"],"status":close.before["market",4,1],
                   "balances.length":z.IntVal(472)})
    require(close.debit=="market" and not close.written,"close consumes the market")
    contracts.append(observations(project,"market_end",8,before,{"balances.length":z.IntVal(0)},
                                  None,z.And(domain,close.ok),"Never 2d Ended"))
    contracts.extend((identity(project),clock(project)))
    return dict(reference=UPSTREAM,targets=["Never."+n for n in PROMISES],scope=__doc__,
                protected_fields=fixed,contracts=contracts,history_proved=False,
                formal_equivalence=False)
