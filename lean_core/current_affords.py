"""Sufficient economic conditions of 11, 23 and 15 on the generated finish.

The trade inputs are sums over the ordered fills in TradeWords.Affords,
including previously locked cash, losses, price differences and credit.
Feed them through the actual generated arithmetic and the final guards
for both roles. No successful finish, final cash or margin decision is
assumed. Use the decoded account model and the earlier per-fill proofs,
including distinct market selection, the checked conversion and margin
bounds, the credit scan, stable nontraded positions and packed flags.
For 23 this is after a matching answer. For 15 use the empty incoming
taker slot and the margin bound on the transferred size. This does not
establish all earlier guards, CPI semantics or every history premise.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_equity import handoff
from current_trading import block, observe
from source_offer import PINS, shape


def fragment(lines,inputs):
    return block([re.sub(r" else [0-9]+$"," else 34",s) for s in lines],inputs)


def fold():
    # Concatenation of two fill prefixes. Owed losses are not machine
    # words until the Ready bound applies to the debt residual.
    def slice_(name):
        a,b,c,d,e,f,g = z.Ints(" ".join(name+x for x in "abcdefg"))
        return a,b,c,d,e,f,g
    def ok(locks,loss,debt,kept,released,realized,pots):
        return z.And(*(v>=0 for v in (locks,loss,debt,kept,released,realized,pots)),
                     loss>=debt,kept+released+loss==locks+realized+debt,
                     realized<=pots+loss-debt)
    a,b = slice_("head"),slice_("tail")
    prove("Affords empty prefix",z.BoolVal(True),ok(*([0]*7)))
    prove("Affords combined lock and market cash",z.And(ok(*a),ok(*b)),
          ok(*(x+y for x,y in zip(a,b,strict=True))))
    # The trade-relevant slice of a market is its paying pots plus the
    # other party's available lock. Losses not covered by a lock are
    # not used by the same fill to back a payment.
    pool,cross,l,r,left,right,dl,dr,aw,bw = z.Ints(
        "pool cross left_lock right_lock loss_a loss_b debt_a debt_b pay_a pay_b")
    collected = left-dl+right-dr
    dom = z.And(words(pool,cross,l,r,left,right,dl,dr,aw,bw),
                dl==left-least(left,l),dr==right-least(right,r),
                aw+bw<=pool+cross+collected)
    prove("Affords share of funds after collection",dom,z.And(
        aw<=pool+cross+r+left-dl,bw<=pool+cross+l+right-dr))
    # Exact same result whether the finish loop tops up the two
    # disjoint rows separately or charges the sum of the two gaps.
    cash,gap,more = z.Ints("cash gap more")
    prove("Affords top up an arbitrary suffix",z.And(words(cash,gap,more)),
          least(cash,gap)+least(cash-least(cash,gap),more)==least(cash,gap+more))


def trade(project,tag,lines,i):
    role = "TM"[i]
    start = lines.index(f"require input_cap{role} >= st_d{role} else 107")
    raw = [s.replace("finishcalc","calc") for s in lines]
    free,debt,release,got,paid = z.Ints("free debt release got paid")
    args = {"input_cap"+role:free,**{"st_"+k+role:v for k,v in
            zip("dfgp",(debt,release,got,paid),strict=True)}}
    pay = fragment(raw[start:start+8],args)
    cash = pay[4+4*i]
    label = "Affords "+str(tag)+" "+role
    here,other,other_mm,other_im,kept,loss,realized,pots = z.Ints(
        "here other other_mm other_im kept loss realized pots")
    counts,credit,estimate,mm,im,upper_mm,upper_im = z.Ints(
        "counts credit estimate mm im upper_mm upper_im")
    need = counts/(2**(16*i))%65536!=0
    stale = counts/(2**(32+i))%2
    cost = paid-got
    required = z.Or(need,cost>0)
    # Bounds supplied by CanTrade/Ready; the aggregate cash inequality
    # includes both portfolios, fees and the absolute price differences.
    # pots is the sum of the paying pools plus the other party's locks.
    base = z.And(words(free,here,other,other_mm,other_im,kept,counts,credit,mm,im),
        *(v>=0 for v in (debt,release,got,paid,loss,realized,pots,estimate)),debt<=free,
        loss>=debt,kept+release+loss==here+realized+debt,realized<=pots+loss-debt,
        free+here+other+pots+got+paid<=MAX,
        kept<=mm,other<=other_mm,other_mm+mm<=MAX,other_im+im<=MAX,
        mm<=upper_mm,im<=upper_im,least(estimate,MAX)<=realized+credit)
    # The sum of traded marginOf terms includes the audit cushion.
    # Credit on a paid gain has moved into cash. The other legs retain
    # their incoming lock and cached requirements.
    affords = z.Implies(required,z.And(stale==0,other==other_mm,
        loss+cost+upper_mm<=free+here,
        z.Implies(need,loss+cost+other_im+upper_im<=free+here+other+estimate)))
    valid = z.And(base,affords)
    prove(label+" settlement",valid,z.And(words(debt,release,got,paid,cash),pay.ok,
          cash+other+kept<=MAX,cash+kept+loss+cost==free+here+realized,
          z.Implies(required,mm<=cash+kept)))
    more = least(cash,mm-kept)
    final,locks = cash-more,other+kept+more
    spec = observe(project,"affords",2,
           dict(debt=debt,released=release,got=got,paid=paid,target=mm),
           dict(free=free,kept=kept),dict(free=final,kept=kept+more),valid,label)
    env = {"finishstate4":counts,"finishstate"+str(1+5*i):final,
           "finishstate"+str(2+5*i):got,"finishstate"+str(3+5*i):paid,
           "finishstate"+str(10+i):credit}
    for j,v in enumerate((locks,other_mm+mm,other_im+im)):
        env[f"finish{i}sum{j}"] = v
    first = raw.index("let calc41:u64 = finishstate4 % 65536")
    middle = raw.index("let calc63:u64 = finishstate4 / 65536")
    stop = raw.index("bid.cash = finishstate1")
    guard = fragment(raw[first:middle] if i==0 else raw[middle:stop],env)
    result = z.And(pay.ok,words(*env.values()),guard.ok,
                   z.Implies(required,locks==other_mm+mm),
                   z.Implies(need,other_im+im<=final+locks+credit))
    prove(label+" final margin guards",valid,result)
    prove(label+" opens using credit",z.And(valid,need,other_im+im>final+locks),result)
    if tag==11:
        # At the mark two reductions add nothing and neither pays.
        # The cash bound comes from VaultCovers on the touched accounts.
        prove(label+" reductions without price freshness",z.And(base,
              z.Not(need),stale==1,paid==0,got==0),result)
    return spec


def takeover(project,lines):
    # TakerIsReady. The prior taker leg is absent and each existing
    # maintenance requirement is funded. For either side the transferred
    # margin cannot exceed the initial margin of the full losing leg.
    free,held,own,taken,mm,im,other,stake,fee,limit,credit = z.Ints(
        "capital held own_initial old_initial received_mm received_im loser_capital stake fee limit credit")
    domain = z.And(words(free,held,own,taken,mm,im,other,stake,fee,limit,credit),
                   own>=held,own+taken<=free+held,mm<=im,im<=taken,
                   free+held+other+stake<=MAX,fee<=stake)
    # The fee is deducted from the loser before clipping; the cash
    # handoff gets zero debt and no other payment on each side.
    kept = least(stake-fee,limit)
    release = stake-fee-kept
    z0 = z.IntVal(0)
    cleaned = [s.replace("step_","") for s in lines]
    c = fragment(cleaned[3262:3264]+cleaned[3288:3296]+cleaned[3301:3309]+
                 cleaned[3333:3341]+cleaned[3346:3372]+cleaned[3378:3402]+cleaned[3408:3414],
                 {183:fee,"st_capL":other,"st_capT":free,652:mm,654:z0,655:z0,
                  656:z0,657:z0,658:z0,668:limit,670:kept,671:z0,672:release,673:z0,674:z0})
    guard = fragment(lines[3501:3517],
                     {721:c[721],722:held+c[723],699:held+mm,701:own+im,750:credit})
    result = z.And(c.ok,c[723]==mm,c[721]+mm==free+fee,guard.ok,
                   held+c[723]==held+mm,own+im<=c[721]+held+c[723])
    prove("Takeover TakerIsReady funds target and initial requirement",domain,result)
    prove("Takeover TakerIsReady equality without credit or fee",
          z.And(domain,own+taken==free+held,fee==0,credit==0,mm>0),result)
    return observe(project,"taker_ready",4,dict(fee=fee,own_margin=own,taken_margin=taken,new_mm=mm),
                   dict(cash=free,held=held,opened=z0),dict(cash=c[721],held=held,opened=c[723]),
                   domain,"Takeover funded target")


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["compiler"]==CURRENT_COMPILER and build["reference"]==UPSTREAM,"offer build")
    proofs,bindings = [],{}
    fold()
    for tag in (11,15,23):
        key = str(tag)
        row = inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and digest==PINS[tag][1]==row["source_sha256"]==
              build["bindings"][key]["source"]==history["selectors"][key]["source_sha256"],
              "offer finish "+key)
        bindings[key] = digest
        source = raw.decode("ascii")
        shape(tag,source)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        if tag==15:
            proofs.append(takeover(project,lines))
        else:
            handoff(tag,lines)
            proofs.extend(trade(project,tag,lines,i) for i in (0,1))
    return dict(targets=["TradeOp11.ReducingAtTheMarkWorks","TradeOp11.TradingWorks",
                         "TradeOp23.AnsweredTradesWork","TakeoverText.Works","TakeoverText.TakerCanCarryIt"],
                scope=__doc__,contracts=proofs,source_sha256=bindings,whole_call_admission=False,
                formal_equivalence=False)
