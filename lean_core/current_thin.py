"""CloseThinText.NoFreeRide and the walk cases of Headline 1a.

Use the decoded Sane and VaultCovers projections of current_walk_witness,
the same settlement in both visits, exact contract conversions, young
active or winding markets on every directional leg, and an unchanged
price and clock between the two calls. Assume the post-refresh UpToDate
facts, including zero new credits or debts on immediate repetition.
The proof selects a route and checks its scalar guards and survivor
conditions. It does not construct an Unsigned execution or prove Reached.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_trading import block, observe
from source_walk import decision, parse
from source_walk_close import Fragment


def routes(project,sources):
    gates = {}
    for tag in (10,12):
        guards,_ = parse(sources[tag],tag,count_closes=(tag==12))
        domain,ok,allowed,free,total = decision(tag,guards,count_closes=(tag==12))
        prove(f"NoFreeRide {tag} source guard",domain,ok==allowed)
        gates[tag] = ok
    gaps = z.IntVector("gap",8)
    need = z.Sum(gaps)
    legal = z.And(domain,free<MAX,*(z.And(x>=0,x<=2**57) for x in gaps))
    cash = free-least(free,total)
    twelve = gates[12]
    # Visit order can be padded to eight slots. The same addition rule
    # applies on a missing row with gap zero. Check the ordered reduction.
    lines = [""]+[s.strip() for s in sources[10].splitlines()]
    a,b,c,d,e,f,h,l = z.Ints("left cash_in credit margin kept pool buffer loan")
    fill = Fragment(lines[1285:1371],{88:c,128:e,109:d,154:h,157:f,158:l,
                                      "free":a,"spare":b})
    valid = z.And(words(a,b,c,d,e,f,h,l),e<=d,fill.ok)
    prove("10 top up rule",valid,z.And(fill[181]==b-least(b,d-e),
          fill[182]==e+least(b,d-e)))
    spare = cash
    for i,gap in enumerate(gaps):
        use = least(spare,gap)
        prove("10 spare prefix "+str(i),legal,z.And(
            spare>=0,spare-use==cash-least(cash,sum(gaps[:i+1])),
            z.Implies(cash>=need,use==gap)))
        spare = cash-least(cash,sum(gaps[:i+1]))
    again = z.substitute(twelve,(free,spare),(total,z.IntVal(0)))
    two = z.And(z.Not(twelve),need>cash)
    prove("NoFreeRide selection",legal,z.And(words(need,spare),
          twelve==(free<=total),z.Implies(z.Not(twelve),gates[10]),
          z.Implies(two,z.And(spare==0,again))))
    prove("NoFreeRide debt tie",z.And(legal,total==free),z.And(twelve,gates[10]))
    prove("NoFreeRide refresh alone",z.And(legal,free>total,need<=cash),spare==cash-need)
    prove("NoFreeRide refresh then close",z.And(legal,two),again)
    return observe(project,"thin_calls",3,dict(free=free,debt=least(total,MAX),gaps=need),{},
            dict(first=z.If(twelve,12,10),last=z.If(z.Or(twelve,two),12,10),
                 calls=z.If(two,2,1),cash=spare),legal,"NoFreeRide call bound")


def covered(project,sources):
    # With no gain waiting, the entire positive booked amount is paid.
    # A negative booking first consumes the lock. The sum of cash,
    # released lock and paid gains minus debt plus retained locks is
    # exactly worthNow. Each retained lock is capped at its margin.
    lock,booked,margin = z.Ints("prior_lock booked mm")
    loss = z.If(booked<0,-booked,0)
    paid = z.If(booked>0,booked,0)
    rem = lock-least(lock,loss)
    due = loss-least(lock,loss)
    kept = least(rem,margin)
    prove("Covered row",z.And(words(lock,margin),booked>=-MAX,booked<=MAX),
          z.And(rem-kept+paid-due+kept==lock+booked,kept<=margin))
    # On a successful liquidation free <= debt. Nonnegative gaps and
    # coverage force equality everywhere, including the chosen row.
    free,total,other,gap,available,prefix,claim = z.Ints(
        "free total other_gaps gap remaining prefix claim")
    dom = z.And(words(free),total>=0,other>=0,gap>=0,free<=total,
                free-total>=other+gap,prefix>=0,claim>=0,prefix+claim<=total,
                available==free-least(free,prefix))
    prove("Covered liquidation cannot be broke or short",dom,
          z.And(gap==0,free==total,claim<=available))
    # A live position has positive maintenance and leastOf <= mm.
    lines = [""]+[s.strip() for s in sources[12].splitlines()]
    side,mark,last,age,slot,threshold,units = z.Ints("side mark last age slot threshold units")
    zero = z.IntVal(0)
    inputs = {1:side,7:zero,11:last,12:age,18:mark,159:zero,175:zero,
              182:margin,193:threshold,"walk_slot":slot}
    gate = Fragment(lines[1398:1466],inputs)
    sane = z.And(words(*inputs.values(),units),side>=1,side<=2,margin>0,threshold<=margin,units>0)
    prove("Covered 12 no close trigger",sane,z.And(gate.ok,*gate.flags,gate[215]==1))
    # In a settled takeover the no-waiting and no-shortfall hypotheses
    # imply cash+locks>=MM and cash+row_lock>=row_mm. Evaluate the
    # precise generated liquidation condition under these consequences.
    lines = [s.strip().replace("step_fn2_calc","calc") for s in sources[15].splitlines()]
    cash,held,row,mm,rowmm,allgain,gain = z.Ints("cash held row mm rowmm allgain gain")
    env = dict(st_capL=cash,st_lockL=held,step_read_41=row,step_read_39=rowmm,
               st_mmL=mm,st_gains=allgain,step_read_38=gain)
    q = block([re.sub(r" else \d+$"," else 34",s) for s in lines[984:1046]],env)
    covered = z.And(words(*env.values()),row<=rowmm,held>=row,mm>=rowmm,
                    held-row<=mm-rowmm,cash+held+allgain>=mm,allgain==0)
    prove("Covered 15 takeover trigger refused",covered,z.And(cash+row>=rowmm,z.Not(q.ok)))
    return observe(project,"covered_position",2,dict(margin=margin,threshold=threshold),
            dict(units=units,locked=margin),
            dict(units=z.If(gate[215]==1,units,0),locked=margin),sane,"Covered active position")


def verify(project,history):
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    sources,bindings = {},{}
    for tag in (10,12,15):
        k = str(tag)
        body = (project/inventory[k]["output"]).read_bytes()
        digest = sha256(body).hexdigest()
        require(inventory[k]["generated"] and digest==history["selectors"][k]["source_sha256"]
                ==inventory[k]["source_sha256"],"thin source "+k)
        sources[tag] = body.decode("ascii")
        bindings[k] = digest
    return dict(scope=__doc__,source_sha256=bindings,formal_equivalence=False,
                targets=["CloseThinText.NoFreeRide","Headline.NobodyTakesWhatIsCovered"],
                contracts=[routes(project,sources),covered(project,sources)],
                assumptions=["NoGainWaits yields full positive settlement on the covered walk",
                             "Active live margin is positive and covers leastOf",
                             "For the covered takeover the settled loser has no unpaid gains and each lock fits its margin",
                             "The two calls have properly ordered writable markets and successful setup"])
