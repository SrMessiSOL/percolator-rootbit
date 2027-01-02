"""Non-vacuity examples in the decoded source model.

Require a concrete satisfying assignment for every listed success. Keep
the account roles, actual call bytes and write predicates of the pinned
handlers. Reuse their independently checked specification programs.
Separate the existence of such inputs from reachability, the loader,
signer and PDA semantics, clock and external-call assumptions. The
ClearPosition examples use a local row and the eight-slot selection
conditions. They do not establish a globally reachable Sane chain.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import prove, require
from current_records import Opening
from current_resolve import Resolve
from current_trading import observe
from source_claim import Claim, M, P, promises as share
from source_close import Close
from source_init import Creation, promises as init
from source_market import CheckedSource, specification
from source_price import Price, MARK, CENTER, WRITES, family
from source_search import Indexed, contract, scan, split


def model(facts):
    solver = z.SolverFor("QF_LIA")
    solver.set(timeout=10000)
    solver.add(z.simplify(facts))
    require(solver.check()==z.sat,"missing example")
    result = solver.model()
    return {d.name():str(result[d]) for d in result.decls() if d.arity()==0}


def record(source,tag):
    if tag==0:
        p = Creation(source)
        allowed,effects = init(p)
        return model(z.And(*p.domain,allowed,p.ok,*effects.values(),
                           p.meta["vault"]["lamports"]==0,p.meta["payer"]["lamports"]==p.rent))
    if tag==2:
        p = CheckedSource(source)
        allowed,state,frame,event,_,_ = specification(p)
        fixed = [(p.ix[j,8],z.IntVal(x)) for j,x in ((33,100),(17,40),(9,555))]
        goal = z.And(*p.domain,p.ok,allowed,state,frame,event)
        return dict(assignment=model(z.substitute(goal,*fixed)),move=100,fee=40,mm=555)
    if tag==16:
        p = Resolve(source)
        return model(z.And(*p.domain,p.ok,p.ix[0,1]==16,p.after["market",376,8]>0))
    if tag==17:
        p = Claim(source)
        allowed,effects,_,_ = share(p)
        # An actual positive payout. Use a fixed exact floor of 10/3.
        fixed = [(p.leg[64,8],z.IntVal(5)),(p.before[M,408,8],z.IntVal(2)),
                 (p.before[M,416,8],z.IntVal(3)),(p.ix[1,1],z.IntVal(7))]
        goal = z.And(*p.domain,p.ok,allowed,*effects.values(),p.before[M,376,8]==5,
                     p.after[P,104,8]==p.before[P,104,8]+3)
        return dict(assignment=model(z.substitute(goal,*fixed)),slot=7,gain=5,num=2,den=3,paid=3)
    p = Opening(source) if tag==5 else Close(source) if tag in (19,26) else CheckedSource(source)
    names = [v["key"] for v in p.meta.values()]
    return model(z.And(*p.domain,p.ix[0,1]==tag,p.ok,
                       z.Distinct(*names) if len(names)>1 else True))


def clearing(source,status,gain,side):
    p = Indexed(source)
    t = contract(p)
    row = p.original
    dom,correct,unique,selected,_,flags,ids,needle = scan(split(source)[1])
    oi = 20 if status==0 else 60
    # The other seven positions are absent. The eighth was selected
    # and is either erased completely or retained with an unpaid gain.
    return model(z.And(dom,correct,unique,selected,needle==p.before["market",8,8],
        flags[-1]==p.active,ids[-1]==row[8],*(v==0 for v in flags[:-1]),
        t["domain"],t["works"],p.ok,p.i==7,p.active==1,p.flags==0,
        t["status"]==status,p.side==side,row[48]==3,t["raw"]==100,t["oi"]==oi,
        p.quotient==3*oi//100,row[64]==gain,row[88]==20,row[72]==25,row[80]==30,
        p.before["market",8,8]==10,p.before["market",352,8]==1,
        p.before["portfolio",112,8]==20,p.before["portfolio",120,8]==25,
        p.before["portfolio",128,8]==30,p.row[0]%256==int(gain>0),p.row[64]==gain))


def price(project,source,witnesses):
    # One slot of positive premium in accrue+ contributes a nonzero
    # funding charge, with no price change and one contract per side.
    for mode in ("first","accrue+"):
        facts = family(source,mode)
        witnesses["4/"+mode] = model(z.And(*facts,z.Int("elapsed")==1))
    state = {240:100,272:0,280:MARK,288:100,296:CENTER,320:5,328:5,
             336:13,344:17,424:0,432:0,440:100,448:CENTER}
    up = Price(source,state,MARK+1,101)
    carry = {**state,**{at:up.after_word(at) for _,at,_ in WRITES}}
    down = Price(source,carry,MARK,102)
    ok = z.And(*up.domain,*down.domain,up.ok,down.ok)
    witnesses["4/reverse"] = model(ok)
    prove("Price examples cut long and reverse",ok,z.And(
          up.after_word(424)==2,up.after_word(304)==up.before_word(304)+3846,
          down.after_word(304)==up.before_word(304),down.after_word(424)==0,
          down.after_word(280)==MARK,down.after_word(448)==CENTER))
    return observe(project,"price_example",4,dict(amount=z.IntVal(50000)),
            dict(index=up.before_word(304),residue=up.before_word(424)),
            dict(index=down.after_word(304),residue=down.after_word(424),
                 peak=up.after_word(304),carry=up.after_word(424)),ok,"Price.Examples")


def verify(project,history):
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    sources,bindings,models = {},{},{}
    for tag in (0,2,4,5,13,14,16,17,19,22,26):
        k = str(tag)
        body = (project/inventory[k]["output"]).read_bytes()
        digest = sha256(body).hexdigest()
        require(inventory[k]["generated"] and digest==inventory[k]["source_sha256"]
                ==history["selectors"][k]["source_sha256"],"example "+k)
        bindings[k] = digest
        sources[tag] = body.decode("ascii")
        if tag not in (4,13):
            models[k] = record(sources[tag],tag)
    for status,gain,side in ((0,0,1),(1,23,2),(1,0,1)):
        models[f"13/{status}/{gain}"] = clearing(sources[13],status,gain,side)
    tick = price(project,sources[4],models)
    require(len(models)==15,"example set")
    return dict(source_sha256=bindings,contracts=[tick],witnesses=models,scope=__doc__,
                formal_equivalence=False,targets=["InitDex.Example","CreateMarket.Example",
                "Cranks.Price.Examples","Cranks.NewPfl.Example","Cranks.WindDown.Example",
                "ClearPosition.Examples","Resolve.Examples","OwnerOps.Examples"])
