"""NoRugText.GainsStayBacked under the current_lending visit model.

Assume unique settled positions and exact aggregate gains, including at the
cut after booking. The traders form an arbitrary distinct subset. Use the
checked arithmetic for the ceiling and the repayment writes, an unchanged
front rate, isolated markets and a continuous unresolved identity. An
unvisited position is unchanged. This proves the group and history induction
under those premises and does not establish Reached or EntryStep.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from rootbit_observations import observations
from source_payout import Payout, specification


def sub(a,b):
    return z.If(a>b,a-b,0)


def funds(pool,cross,lent,cap):
    return pool+least(cross,sub(cap,lent))


def payment(project,tag,p,dom,pool,cross,lent,cap,total,claim):
    # Same checked Fragment as current_lending. Keep the real branch
    # that can pay only a portion of a gain from the realized pool.
    walk = tag in (10,12)
    q,paid,out,left,a,b = ((140,150,155,157,154,158) if walk else (194,198,203,205,202,206))
    available = funds(pool,cross,lent,cap)
    remains = funds(p[left],p[a],p[b],cap)
    bounds = z.And(dom,claim<=total)
    prove("Gains payment and funding "+str(tag),bounds,z.And(
        p[q]==available,p[paid]<=claim,p[out]+p[paid]==total,remains+p[paid]==available,
        z.Implies(p[paid]>0,(total-claim if walk else p[out])<=remains)))
    return observations(project,"gain_funds",2,
        {"balances.key":z.IntVal(0),"paid":p[paid],"claim":claim,"balances.funds":available,
         "balances.outstanding":total},
        {"balances.funds":remains,"balances.outstanding":p[out]},None,bounds,
        "NoRugText.GainsStayBacked payment "+str(tag))


def induction():
    # First induct over ps. bookedIn is arbitrary, even for clipped gains.
    # No assumption that a payment goes to a member of this subset.
    old,new,spent,before,after,book = z.Ints("old new spent before after booked")
    def inv(x,y,g):
        return z.And(x>=0,y>=0,g>=0,x<=y+g)
    prove("Gains empty subset",z.BoolVal(True),inv(0,0,0))
    lost,paid = sub(before,book),sub(book,after)
    prove("Gains paid and lost over ps",z.And(inv(old,new,spent),before>=0,after>=0,book>=0),
          inv(old+before,new+after,spent+lost+paid))
    # Joint payment leaves the remaining total covered. For a partial
    # payment to one portfolio, the other portfolios are covered. A
    # subset containing that portfolio counts the payment in spent.
    f,g,total = z.Ints("funds_in funds_out total_in")
    cover = least(old,f)
    amount,claim,booked,unpaid = z.Ints("amount claim booked unpaid")
    member = z.Bool("recipient_in_subset")
    partial = z.And(amount>0,amount<=claim,claim<=total,g+amount>=f,total-claim<=g,
                    booked>=claim,unpaid==claim-amount,
                    z.If(member,spent>=sub(booked,unpaid),new<=total-claim))
    prove("Gains partial payment, recipient in or out",partial,z.Or(new<=g,g+spent>=f))
    preserved = z.Or(g+spent>=f,new<=g,z.And(old<=total,least(total,f)<=g))
    step = z.And(inv(old,new,spent),f>=0,g>=0,preserved)
    prove("Gains arbitrary subset",step,cover<=least(new,g)+spent)
    first,gone = z.Ints("first gone")
    prove("Gains Tallied.done",first>=0,inv(first,first,z.IntVal(0)))
    prove("Gains Tallied.between",inv(first,cover,gone),inv(first,cover,gone+0))
    prove("Gains Tallied.entry",z.And(inv(first,cover,gone),step),
          inv(first,least(new,g),gone+spent))


def verify(project,history):
    cases = history["selectors"]
    writers = sorted(int(k) for k,row in cases.items() if any(
        lo<392 and hi>360 for _,lo,hi in row["market_write_ranges"]))
    require(writers==[2,8,9,10,11,12,15,16,17,23,24],"unclassified gain writer "+str(writers))
    # Creation, resolution and claims are excluded by current_tallied.
    # 8 and 24 cannot reduce cross as checked by current_vault. All
    # other framed tags leave the inputs alone. A bigger pot with
    # the same lent amount can only raise the ceiling at that rate.
    pool,cash,lent,extra,repaid,cap,higher = z.Ints("pool cash lent extra repaid cap higher")
    dom = z.And(words(pool,cash,lent,extra,repaid),cap>=0,higher>=cap,repaid<=lent)
    prove("Gains credit and repayment",dom,z.And(
        funds(pool,cash+extra,lent,higher)>=funds(pool,cash,lent,cap),
        funds(pool+extra,cash+repaid,lent-repaid,cap)>=funds(pool,cash,lent,cap)))
    a,b,r = z.Reals("sum_before sum_after rate")
    prove("Gains nondecreasing cap numerator",z.And(a>=0,a<=b,r>=0),
          a*r<=b*r,"QF_NRA")
    u,v = z.Ints("num_before num_after")
    prove("Gains nondecreasing quotient",z.And(u>=0,v>=u),u/10000<=v/10000)
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["9"]
    raw = (project/row["output"]).read_bytes()
    require(sha256(raw).hexdigest()==cases["9"]["source_sha256"],"Op 9 binding")
    p = Payout(raw.decode("ascii"))
    bounds,allowed,_,_,_ = specification(p,9)
    x,y = (term[0] for term in p.products)
    m = lambda i: p.before["market",i,8]
    prior = funds(m(360),m(368),m(384),x/10000)
    post = funds(m(360),p.after["market",368,8],m(384),y/10000)
    valid = z.And(bounds,p.ok,p.before["market",4,1]!=2)
    prove("Gains live pot withdrawal",valid,z.And(allowed,least(m(376),prior)<=post))
    induction()
    return dict(writers=writers,scope=__doc__,target="NoRugText.GainsStayBacked",
                history_proved=False,formal_equivalence=False)
