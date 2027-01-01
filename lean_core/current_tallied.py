"""NoRugText.BankruptcyBufferStays on an unresolved, surviving market.

Use Core's successful loaded-record semantics and the footprint in
current_price_history. Assume stable account identity, isolated records,
one visit to a given market in 12, the settlement and conversion premises
of current_walk and the checked product model of source_payout. Rollback,
other programs and passage of time preserve the record. The induction
is on these transitions, not a derivation of EntryStep or reachability.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_resolve import Resolve
from rootbit_observations import observations
from source_claim import Claim, M, linear, promises
from source_credit import Credit
from source_market import CheckedSource, specification as creation
from source_payout import Payout, specification


def cost(b,post,n,m):
    return z.If(z.And(m<n,post<b),b-post,0)


def observe(project,tag,domain,b,post,n,m,ask=None):
    floor,key = z.Ints("tally_floor tally_market")
    limit = least(floor,MAX)
    protected = least(b,limit)
    domain = z.And(domain, floor>=0, key>=0, key<2**256,
                   True if ask is None else floor<=ask)
    label = "BankruptcyBufferStays "+str(tag)
    paid = cost(b,post,n,m)
    prove(label+" local",domain,z.And(words(b,post,n,m),protected==least(b,floor),
                                      protected<=least(post,floor)+paid))
    return observations(project,"buffer_floor",4,
        {"balances.key":key,"floor":limit,"next_buffer":post,"next_legs":m,
         "balances.buffer":b,"balances.legs":n,"balances.protected":protected,
         "balances.paid":z.IntVal(0)},
        {"balances.buffer":post,"balances.legs":m,"balances.protected":protected,
         "balances.paid":paid},None,domain,label)


def induction():
    first,b,post,n,m,floor,gone = z.Ints("first b post n m floor gone")
    initial = least(first,floor)
    domain = z.And(words(first,b,post,n,m),floor>=0,gone>=0)
    def inv(x,spent):
        return z.And(spent>=0,initial<=least(x,floor)+spent)
    prove("Buffer Tallied.done",domain,inv(first,0))
    step = z.And(domain,inv(b,gone))
    paid = cost(b,post,n,m)
    prove("Buffer Tallied.between",step,z.And(cost(b,b,n,n)==0,inv(b,gone)))
    prove("Buffer Tallied.entry",z.And(step,least(b,floor)<=least(post,floor)+paid),
          z.And(inv(post,gone+paid),initial<=post+gone+paid))


def verify(project,history,walk):
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    cases = history["selectors"]
    writers = sorted(int(k) for k,v in cases.items() if any(
        a<400 and 392<b for _,a,b in v["market_write_ranges"]))
    require(writers==[2,8,12,16,17,24,25],"unclassified buffer writer")
    def source(tag):
        key = str(tag)
        raw = (project/rows[key]["output"]).read_bytes()
        require(sha256(raw).hexdigest()==cases[key]["source_sha256"],"buffer binding "+key)
        return raw.decode("ascii")
    # No continuous unresolved identity can use any of these transitions.
    new = CheckedSource(source(2))
    *_,square,product = creation(new)
    a,b = z.Ints("move_square fee_swing")
    created = z.substitute(new.ok,(product,b),(square,a))
    prove("Buffer creation needs blank record",z.And(*new.domain,created),
          new.before["market",0,4]==0)
    resolved = Resolve(source(16))
    prove("Buffer resolution ends interval",z.And(*resolved.domain,resolved.ok),
          resolved.after["market",4,1]==2)
    def has_key(state,role):
        return z.Or(*(state[role,at,8]!=0 for at in range(144,176,8)))
    prove("16 keeps a keyed bankruptcy buffer",z.And(*resolved.domain,resolved.ok,
          has_key(resolved.before,"market")),
          resolved.after["market",392,8]==resolved.before["market",392,8])
    claim = Claim(source(17))
    _,_,product,ratio = promises(claim)
    x,y = z.Ints("claim_product_bound claim_ratio_bound")
    ok = linear(z.simplify(z.substitute(claim.ok,(ratio,y),(product,x))))
    prove("Claim needs resolved market",z.And(*claim.domain,ok,x>=0,x<=MAX**2,y>=0,y<=MAX**2),
          claim.before[M,4,1]==2)
    live_key = z.And(*claim.domain,ok,x>=0,x<=MAX**2,y>=0,y<=MAX**2,has_key(claim.before,M))
    post = linear(z.simplify(z.substitute(claim.after[M,392,8],(ratio,y),(product,x))))
    prove("17 keeps a keyed bankruptcy buffer",live_key,post==claim.before[M,392,8])
    require(cases["26"]["closed"]==["market"],"missing close")
    # For every other tag the footprint fixes the balance. Allow an
    # arbitrary change of activeLegs, including a decrease.
    b,n,m = z.Ints("unchanged_buffer legs_before legs_after")
    specs = [observe(project,"frame",words(b,n,m),b,b,n,m)]
    for tag in (8,24):
        p = Credit(source(tag))
        domain = z.And(*p.domain,p.ix[0,1]==tag,p.ok)
        at = lambda state,i: state["goal",i,8]
        specs.append(observe(project,tag,domain,at(p.before,392),at(p.after,392),
                             at(p.before,352),at(p.after,352)))
    require(walk["source_sha256"]["12"]==cases["12"]["source_sha256"] and
            walk["buffer_step"]["file"]=="buffer_floor.root","missing liquidation step")
    specs.extend([walk["buffer_step"],walk["interest"]])
    p = Payout(source(25))
    bounds,allowed,_,operands,_ = specification(p,25,full_buffer_if_uncleared=True)
    m = lambda i: p.before["market",i,8]
    unc = z.Or(z.And(m(320)==0,m(336)!=0),z.And(m(328)==0,m(344)!=0))
    ask = z.If(unc,m(392),-((-p.products[1][0])/10000))
    # CountsAreExact ranges over all positions. On a list of length
    # zero or more, a zero directional count forces both sums to vanish.
    u,v,n,d,side = z.Ints("prior_long prior_short prior_legs basis side")
    def empty(a,b,c):
        return z.And(a>=0,b>=0,c>=0,z.Implies(c==0,z.And(a==0,b==0)))
    prove("No positions empty",z.BoolVal(True),empty(0,0,0))
    prove("No positions cons",z.And(empty(u,v,n),d>=0),
          empty(u+z.If(side==1,d,0),v+z.If(side==2,d,0),n+z.If(side==0,0,1)))
    # At each multiplication by zero the exact product is zero, even
    # if price, rate and buffer are all positive.
    zero = z.And(bounds,empty(m(336),m(344),z.IntVal(0)),m(320)<=m(336),m(328)<=m(344),
                 *(z.Implies(a==0,x==0) for (a,_),(x,*_) in zip(operands,p.products,strict=True)))
    prove("25 NothingAskedWithoutPositions",zero,z.And(z.Not(unc),ask==0))
    from current_trading import observe as projection
    specs.append(projection(project,"empty_buffer",1,dict(long_units=m(336),short_units=m(344),
                            long_open=m(320),short_open=m(328)),{},dict(ask=ask),zero,
                            "PotPayout.NothingAskedWithoutPositions"))
    success = z.And(bounds,p.ok)
    prove("25 requires the buffer authority",success,
          z.And(p.signed,p.before["market",144,32]!=0,
                p.meta["authority"]["key"]==p.before["market",144,32]))
    prove("25 honors the pre-withdrawal ask",success,
          z.And(allowed,ask<=p.after["market",392,8]))
    specs.append(observe(project,25,success,m(392),p.after["market",392,8],
                         m(352),p.after["market",352,8],ask))
    induction()
    return dict(contracts=specs,writers=writers,targets=["NoRugText.BankruptcyBufferStays","PotPayout.NothingAskedWithoutPositions",
                         "PortfolioText.OthersInTheMarket"],
                source_sha256={k:v["source_sha256"] for k,v in cases.items()},
                scope=__doc__,history_proved=False,formal_equivalence=False)
