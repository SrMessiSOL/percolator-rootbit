"""HeldIn and the count component of Sane over distinct portfolios.

The fold is over finite lists of arbitrary length. Successful visits act
on one or two distinct rows, with zero contributions for absent records.
Use current_counts and current_count_trade for the other three lanes.
Assume Sane at entry, the decoded Core model, identity and isolation of
records, correct units and successful visit handoffs. Between calls the
environment leaves Core records alone. This checks inductive steps under
these premises, not preservation of every clause of Sane or Reached.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import TAGS
from current_trading import block, chunk, observe
from source_claim import Claim, M, linear, promises
from source_offer import PINS, shape
from source_search import Indexed, contract
from source_walk_close import Fragment


def residual(label, domain, total, part, out, kept):
    # Extend any watched subset with the visited records, once each.
    # Their old weights are available even if neither belongs to the
    # subset. After the update it can omit either or both again.
    rest,chosen = z.Ints("sane_rest sane_chosen")
    bounds = z.And(domain,0<=part,part+rest<=total,rest>=0)
    prove(label+" residual",bounds,z.And(
        words(rest,part,total,out,kept),
        total-part==out-kept,rest+kept<=out,
        (rest+part==total)==(rest+kept==out),
        z.Implies(z.And(chosen>=0,chosen<=kept),rest+chosen<=out)))
    return rest,bounds


def gain(project,tag,domain,total,part,out,kept):
    label = "Sane gains "+str(tag)
    rest,bounds = residual(label,domain,total,part,out,kept)
    return observe(project,"sane_holdings",2,dict(others=rest,next_part=kept),
                   dict(total=total,part=part),dict(total=out,part=kept),bounds,label)


def walk(project,tag,source):
    # Both passes execute the same settlement. Only the second commits.
    # current_backed checks the price cuts, the payment and the final
    # stores, including the zeroing branches of refresh and liquidation.
    lines = [""]+[s.strip().replace("look_","") for s in source.splitlines()]
    prior,total,rise,fall,lock = z.Ints("prior total rise fall lock")
    book = Fragment(lines[216:282]+lines[308:332],
                    {49:rise,65:fall,4:prior,34:total,5:lock})
    dom = z.And(words(prior,total,rise,fall,lock),prior<=total,z.Or(rise==0,fall==0))
    prove(f"Sane walk {tag} booked",dom,z.And(book.ok,*book.flags,
          book[78]-book[86]==total-prior,words(book[78],book[86])))
    # The ceiling cut is arbitrary and checked for fit.
    cash,pool,lent,live,cap = z.Ints("cash pool lent live cap")
    from current_lending import section
    body = section(lines,129,159)
    op = "let calc133:u128 = u128(calc132) * u128(calc22) / u128(10000)"
    body[body.index(op)] = "let calc133:u128 = u128(ceiling)"
    unpaid = lines.index("var calc159:u64 = 0")
    p = Fragment(body+lines[unpaid:unpaid+6],
                 {81:cash,83:pool,84:lent,86:book[86],78:book[78],23:live,"ceiling":cap})
    success = z.And(dom,words(cash,pool,lent,live,cap),live<=1,p.ok)
    return gain(project,tag,success,total,prior,p[155],p[159])


def trade(project,tag,source):
    shape(tag,source)
    lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
    d = {11:0,15:159,23:29}[tag]
    roles = ("taker","loser") if tag==15 else ("bid","ask")
    reads = (31,38) if tag==15 else (28,35)
    targets = {11:(213,214),15:(651,667),23:(545,561)}[tag]
    require("let step_read_8:u64 = market.totalPosPnl" in lines and
            f"market.totalPosPnl = calc{203+d}" in lines,"market gain wire")
    for i,(role,n,m) in enumerate(zip(roles,reads,targets,strict=True)):
        require(f"let step_read_{n}:u64 = load64({role}, step_row_{i} + 64)" in lines and
                f"store64(tail({role}), step_tail_{i} + 64, calc{m})" in lines,"row gain wire")
    incoming = tuple("step_read_"+str(n) for n in reads)
    claims = {11:incoming,15:(190,197),23:(52,59)}[tag]
    locks = {11:("step_read_31","step_read_38"),15:(193,200),23:(55,62)}[tag]
    # The side permutation cannot detach a gain from its contribution.
    if tag!=11:
        u,v,flag = z.Ints("first_gain second_gain orientation")
        for src,dst in ((incoming,claims),((213+d,214+d),targets)):
            b = block(chunk(lines,dst[0],6)+chunk(lines,dst[1],6),
                      {src[0]:u,src[1]:v,(186 if tag==15 else 48):flag})
            prove(f"Sane {tag} gains orientation {dst}",words(u,v,flag),
                  z.And(b.ok,b[dst[0]]+b[dst[1]]==u+v))
    a,b,total = z.Ints("a b total")
    dom = z.And(words(a,b,total),a+b<=total)
    owed = total
    pending = []
    for i,prior in enumerate((a,b)):
        n = d+52*i
        won,lost,lock = z.Ints(f"win{i} loss{i} lock{i}")
        inputs = {("step_read_8" if i==0 else 114+d):owed,claims[i]:prior,
                  locks[i]:lock,85+n:won,101+n:lost}
        r = block(chunk(lines,103+n,50)+chunk(lines,121+n,18),inputs)
        dom = z.And(dom,words(won,lost,lock))
        pending.append(r[122+n])
        owed = r[114+n]
        prove(f"Sane {tag} clip and book {i}",dom,z.And(r.ok,words(owed,*pending),
              owed==total-a-b+sum(pending)+(b if i==0 else 0)))
    # Use a fresh cut for the joint payout. The previous step provides
    # its entire precondition, including the bound for the second payer.
    left,right,x,y,cash,pool,lent,funds,live = z.Ints(
        "left right cash_a cash_b insurance pool lent funds live")
    booked = total-a-b+left+right
    both = lines.index(f"require calc{122+d} <= {MAX} - calc{174+d} else 34")
    p = block(lines[both:both+2]+chunk(lines,195+d,80),
              {122+d:left,174+d:right,121+d:x,173+d:y,166+d:booked,194+d:funds,
               4:live,180+d:pool,178+d:cash,181+d:lent})
    ok = z.And(words(a,b,total,booked,left,right,x,y,cash,pool,lent,funds,live),
               a+b<=total,live<=1,p.ok)
    return gain(project,tag,ok,total,a+b,p[203+d],p[213+d]+p[214+d])


def retire(project,tag,source):
    if tag==13:
        p = Indexed(source)
        total = p.before["market",376,8]
        prior = p.original[64]
        return gain(project,tag,z.And(contract(p)["domain"],p.ok),total,prior,total,p.row[64])
    p = Claim(source)
    _,_,product,ratio = promises(p)
    wide,q = z.Ints("claim_wide claim_quotient")
    def cut(expr):
        return linear(z.simplify(z.substitute(expr,(ratio,q),(product,wide))))
    ok = z.And(*p.domain,0<=wide,wide<=MAX**2,0<=q,q<=MAX**2,cut(p.ok))
    return gain(project,tag,ok,p.before[M,376,8],p.leg[64,8],
                cut(p.after[M,376,8]),cut(dict(p.clear)[64]))


def fold():
    # A distinct list splits into untouched members and up to two
    # selected members. A previously unseen key cannot consume the
    # same row twice. The partial sums here are mathematical naturals.
    first,second,key,u,v,x,y,r,old,new,prior,post = z.Ints(
        "first second key u v x y r old new prior post")
    taken,seen = z.Bools("taken seen")
    def split(r,old,new,taken,seen):
        return z.And(r>=0,old==r+z.If(taken,u,0)+z.If(seen,v,0),
                     new==r+z.If(taken,x,0)+z.If(seen,y,0))
    empty = z.BoolVal(False)
    prove("heldIn empty",z.BoolVal(True),split(0,0,0,empty,empty))
    hit,match = key==first,key==second
    dom = z.And(split(r,old,new,taken,seen),first!=second,prior>=0,
                z.Implies(hit,z.Not(taken)),z.Implies(match,z.Not(seen)))
    same = z.Not(z.Or(hit,match))
    prove("heldIn cons",dom,split(r+z.If(same,prior,0),
          old+z.If(hit,u,z.If(match,v,prior)),new+z.If(hit,x,z.If(match,y,prior)),
          z.Or(taken,hit),z.Or(seen,match)))
    # A nonparticipating second position contributes zero. A fresh
    # empty portfolio can be inserted, an empty one can be removed.
    bounds = z.And(split(r,old,new,taken,seen),u>=0,v>=0,x>=0,y>=0,
                   r+u+v<=prior,prior-u-v==post-x-y)
    prove("heldIn preservation",bounds,z.And(old<=prior,new<=post,
          z.Implies(z.And(taken,seen,old==prior),new==post)))
    prove("heldIn empty market",z.And(r==0,u==0,v==0,prior==0),r+u+v==prior)


def verify(project,history):
    from current_counts import PINS as other
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    contracts,bindings = [],{}
    fold()
    for tag in TAGS:
        key = str(tag)
        frame = history["selectors"][key]
        body = (project/inventory[key]["output"]).read_bytes()
        digest = sha256(body).hexdigest()
        require(frame["source_sha256"]==inventory[key]["source_sha256"]==digest,
                "heldIn source "+key)
        bindings[key] = digest
        writes = any(a<384 and b>376 for _,a,b in frame["market_write_ranges"])
        require(writes==(tag in (2,10,11,12,15,17,23)),"totalPosPnl writer "+key)
        if tag not in (2,10,11,12,13,15,17,23,26):
            continue
        require(digest==(other[tag] if tag in other else PINS[tag][1]),"heldIn digest "+key)
        source = body.decode("ascii")
        if tag==2:
            require("store64(market.empty, word * 8, 0)" in source and
                    "for word in 0..16" in source and 320+7*8==376,"fresh total")
        elif tag==26:
            require("require market.active_legs == 0 else 119" in source and
                    "require market.positive_pnl == 0 else 119" in source,"close guards")
            side,owed,legs,due = z.Ints("side owed legs due")
            # Singleton heldIn and nonempty positions imply no reference
            # to a market whose two close guards succeeded.
            prove("close cannot orphan a row",
                  z.And(words(side,owed,legs,due),z.Or(side!=0,owed>0),
                        z.If(side==0,0,1)<=legs,owed<=due),z.Or(legs!=0,due!=0))
        else:
            check = walk if tag in (10,12) else retire if tag in (13,17) else trade
            contracts.append(check(project,tag,source))
    return dict(contracts=contracts,source_sha256=bindings,scope=__doc__,
                targets=["Headline.KeepsSane","Headline.StaysSane","Never.CountsAreExact"],
                formal_equivalence=False,history_proved=False)
