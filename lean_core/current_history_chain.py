"""A common balance ledger for the one-dead-market release.

Use Exit.EverybodyLeavesADeadMarket's holder restriction: each portfolio
in this release has only this market, possibly no position. A portfolio's
physical slot need not be zero. Prefixes are of arbitrary length and the
same token destination can recur. A watched subgroup and the other DEX
liabilities are carried through the same writes as the market counters.

Use the decoded Sane, ExactCounts, VaultCovers, date, record identity,
load, transfer and frame projections of the source reports. The rounded
price movement and refreshed margins are the existing arithmetic cuts.
NoGainCut is used only to identify the unclipped gains. The three Tallied
statements apply on their respective keep intervals, in particular not to
a resolved market for StillLive or AsksAtLeast. This is not a proof for
unrelated instructions, an arbitrary multi-market holder, or raw VM states.
"""
import json
from dataclasses import dataclass, replace

import z3 as z
from backing_invariants import MAX, least, prove, require, words
from current_exit_history import Native, Z, keys, bit, payment, MKTP, PFLO
from current_exit_join import fixed_share, arithmetic
from current_sane_history import KEEPS, STAYS, LOCK, BUFFER, GAINS
from source_market import fits
from source_walk import excess


@dataclass(frozen=True)
class Holder:
    cash: object
    lock: object
    gain: object
    side: object
    units: object
    mm: object
    im: object
    entry: object
    flag: object

    def money(self):
        return self.cash+self.lock

    def flat(self):
        return z.And(self.side==0,self.units==0,self.mm==0,self.im==0,self.lock==0)

    def valid(self):
        return z.And(words(*vars(self).values()),fits(self.flag,4),self.side<=2,
            self.mm<=2**57,self.im<=2**57,
            (self.side==0)==(self.units==0),z.Implies(self.side==0,self.flat()))


@dataclass(frozen=True)
class Market:
    status: object
    since: object
    pool: object
    cross: object
    lent: object
    buffer: object
    rewards: object
    owed: object
    longs: object
    shorts: object
    legs: object
    numerator: object
    denominator: object

    def pots(self):
        return self.pool+self.cross+self.buffer+self.rewards

    def funds(self,limit):
        return self.pool+least(self.cross,excess(limit,self.lent))

    def valid(self):
        return z.And(words(*vars(self).values()),self.status<=2,
            z.Or(self.pool==0,self.lent==0),self.numerator<=self.denominator,
            z.Implies(self.status==2,self.lent==0))


@dataclass(frozen=True)
class State:
    h: Holder
    m: Market
    vault: object
    receipt: object

    def stock(self):
        return self.h.money()+self.m.pots()


class Chain:
    """A call returns definitions for its outputs, never an assumed guard.

    At each cut prove *all* pending guards and the handoff to the next
    block. Replace definitions only by consequences just proved. Guarded
    calls retain every old field on the branch with no instruction.
    """
    def __init__(self,native,domain):
        self.native = native
        self.facts = [domain]
        self.binding = None
        self.tickets = {}
        self.defs,self.guards,self.steps = [],[],[]

    def let(self,expr):
        x = z.FreshInt("stored")
        self.defs.append(x==expr)
        return x

    def run(self,name,key,inputs,record,when=None,signer=None):
        step = self.native(name,key,inputs,record,signer)
        self.guards.append(step.admit if when is None else z.Implies(when,step.admit))
        self.steps.append(name)
        def read(k,v):
            result = getattr(step,k)
            return self.let(result if when is None else z.If(when,result,v))
        from types import SimpleNamespace
        return SimpleNamespace(**{k:read(k,v) for k,v in record.items()})

    def cut(self,name,*conclusions):
        domain = z.And(*self.facts,*self.defs)
        goal = z.And(*self.guards,*conclusions)
        prove("History joint "+name,domain,goal,timeout_ms=60_000)
        if self.binding is not None:
            pay,exact = self.binding
            # Specialize the entire implication, including the actual
            # guarded writes, never just its final balance equation.
            statement = z.Implies(domain,goal)
            applied = z.substitute(statement,(pay,exact))
            require(z.eq(z.substitute(applied,(exact,pay)),statement),
                    "changed native quote binding")
        self.facts.extend(conclusions)
        self.guards.clear()
        self.defs.clear()


def holding(chain,k,r,other,member):
    return chain.run("sane_history_step",k,
        dict(chosen=bit(member),side=r.side,units=r.units,gain=r.gain),other)


def vault(chain,ctx,a,b):
    # 'rest' includes arbitrary other obligations of this DEX. The
    # unchanged headroom covers any choice of the written keys as well.
    included = z.If(ctx.take_p,b.h.money(),0)+z.If(ctx.take_m,b.m.pots(),0)
    result = chain.run("sane_history_vault",ctx.box,
        dict(next_tokens=b.vault,next_sol=ctx.sol,next_state=1,
             prior_written=a.stock(),next_written=b.stock(),included=included),
        dict(tokens=a.vault,sol=ctx.sol,state=1,selected=ctx.rest))
    return z.And(result.selected==ctx.rest+included,result.selected<=result.tokens,
              result.tokens==b.vault,b.stock()+ctx.rest<=result.tokens,
              b.vault-b.stock()==a.vault-a.stock())


class Context:
    def __init__(self):
        self.p,self.m,self.dex,self.box,self.owner,self.to,self.token,self.mint,self.pid = z.Ints(
            "holder market dex vault_key owner destination token mint pid")
        self.now,self.later,self.sol,self.rent,self.p_rent,self.j = z.Ints(
            "now later vault_sol market_sol portfolio_sol physical_slot")
        self.rest,self.limit = z.Ints("other_obligations credit_ceiling")
        self.take_p,self.take_m,self.chosen = z.Bools("choose_portfolio choose_market in_group")
        self.tags = dict(zip(("cross_key","buffer_key","reward_key"),z.Ints("cross buffer reward")))
        self.suffix = dict(zip(("longs","shorts","legs","owed"),
                               z.Ints("tail_long tail_short tail_count other_gains")))
        # The group is one arbitrary subset. The witnesses of Counted
        # supply all raw units and legs outside this one portfolio.
        self.group = dict(zip(("longs","shorts","legs","owed"),
                               z.Ints("group_long group_short group_count group_gains")))

    def valid(self):
        return z.And(keys(self.p,self.m,self.dex,self.box,self.owner,self.to,
                 self.token,self.mint,self.pid),self.p!=self.m,
            words(self.now,self.later,self.sol,self.rent,self.p_rent,self.j,
                  self.limit,self.rest,*self.suffix.values(),*self.group.values()),
            self.now<=self.later,self.sol>0,self.rent>0,self.p_rent>0,self.j<8,
            *(z.Or(v==0,v==1) for v in self.tags.values()),
            *(x<=self.suffix[k] for k,x in self.group.items()))


def contributions(r):
    return dict(longs=z.If(r.side==1,r.units,0),shorts=z.If(r.side==2,r.units,0),
                legs=bit(r.side!=0),owed=r.gain)


def inv(ctx,s):
    # An excess of totalPosPnl over the actual sum is retained inside
    # suffix.owed. Counted never requires equality for unpaid gains.
    return z.And(s.h.valid(),s.m.valid(),words(s.vault,s.receipt),
           s.stock()+ctx.rest<=s.vault,s.vault<MAX,
           *(getattr(s.m,k)==ctx.suffix[k]+x for k,x in contributions(s.h).items()))


def tally(chain,key,name,old,new,charge,keep):
    # The incoming Tallied prefix is arbitrary. Do not postulate the
    # bound for the next prefix. The natural sum can exceed a word.
    if name in chain.tickets:
        initial,spent,prev,stored,remaining,alive = chain.tickets[name]
        same = z.Implies(z.And(keep,alive),old==prev)
    else:
        initial,spent = z.Ints(name+"_initial "+name+"_spent")
        alive = z.And(words(initial),spent>=0,initial<=old+spent)
        stored,remaining = least(spent,MAX),excess(initial,spent)
        same = z.BoolVal(True)
    active = z.And(keep,alive)
    n = spent+charge
    t = chain.run("booked_tally",key,dict(initial=initial,charge=least(charge,MAX)),
        dict(spent=stored,remaining=remaining),when=active)
    chain.tickets[name] = initial,n,new,t.spent,t.remaining,active
    return z.And(same,z.Implies(active,z.And(charge>=0,t.spent==least(n,MAX),
        t.remaining==excess(initial,n),t.remaining<=new,initial<=new+n)))


def tracked(chain,c,a,b,booked,deficit):
    # The same membership decision and physical writer drive heldIn,
    # bookedBy, and backed. StillLive ends before resolution.
    old = holding(chain,c.m,a.h,c.group,c.chosen)
    new = holding(chain,c.m,b.h,c.group,c.chosen)
    bounds = []
    for name in c.group:
        bounds.extend([getattr(old,name)<=getattr(a.m,name),
                       getattr(new,name)<=getattr(b.m,name)])
    keep = z.And(a.m.status!=2,b.m.status!=2)
    charge = chain.run("booked_position",c.p,
        dict(old_entry=a.h.entry,new_entry=b.h.entry,present=bit(z.Or(b.h.side!=0,b.h.gain>0)),
             gain=booked,deficit=deficit),
        dict(prior=a.h.gain,unpaid=b.h.gain,booked=0,lock_loss=0,paid=0,lost=0))
    after = least(b.m.funds(c.limit),new.owed)
    before = least(a.m.funds(c.limit),old.owed)
    spent = z.If(c.chosen,charge.paid+charge.lost,0)
    # The rates do not change, and the lending base cross+lent is
    # identical on the winding branch, even if the sum exceeds MAX.
    chain.cut("same group at the actual written row",*bounds,keep,
        old.owed==c.group["owed"]+z.If(c.chosen,a.h.gain,0),
        new.owed==c.group["owed"]+z.If(c.chosen,b.h.gain,0),
        b.m.cross+b.m.lent==a.m.cross+a.m.lent,
        before<=after+spent,words(before,after,spent),charge.lock_loss==deficit)
    # AsksAtLeast is a predicate on a kept prefix. The local decrease
    # here is exactly the debit with a drop in the count. A lossless
    # 13 can also reduce that count and charges zero.
    floor,bfloor = z.Ints("lock_floor buffer_floor_nat")
    protected = least(a.m.buffer,bfloor)
    buf = chain.run("buffer_floor",c.m,dict(floor=least(bfloor,MAX),
        next_buffer=b.m.buffer,next_legs=b.m.legs),
        dict(buffer=a.m.buffer,legs=a.m.legs,protected=protected,paid=0),
        when=bfloor>=0)
    broken = z.If(b.m.legs<a.m.legs,excess(a.m.buffer,b.m.buffer),0)
    same = z.And(a.h.side!=0,b.h.side==a.h.side,b.h.units>=a.h.units,
                 floor>=0,floor<=a.h.mm,floor<=b.h.mm)
    chain.cut("Tallied before the stop conditions",
        z.Implies(bfloor>=0,buf.paid==broken),
        tally(chain,c.m,"group",before,after,spent,keep),
        tally(chain,c.m,"bank",protected,least(b.m.buffer,bfloor),buf.paid,
              z.And(keep,bfloor>=0)),
        tally(chain,c.p,"lock",least(a.h.lock,floor),least(b.h.lock,floor),
              charge.lock_loss,same))


def start(chain,c,s,last,age):
    # The invocation is omitted on an already winding market. The clock
    # step acts on the same record, including its actual wind marker.
    m = s.m
    w = chain.run("wind_down",c.m,dict(record_rent=c.rent,record_marker=MKTP,slot=c.now),
        dict(status=m.status,last_slot=last,max_age=age,wind_down_slot=m.since),
        when=m.status==0)
    tick = chain.run("sane_history_frame",c.m,dict(next_sol=c.rent,next_slot=c.later),
        dict(sol=c.rent,slot=c.now,datum=w.wind_down_slot,premium=c.premium))
    b = replace(s,m=replace(m,status=w.status,since=tick.datum))
    chain.cut("14 then time then a dated winding state",inv(c,b),
        b.m.status==1,b.m.since<c.later,tick.slot==c.later,
        vault(chain,c,s,b))
    return b


def settle(chain,c,a,rise,fall,index,mm,im,had,converted):
    # One ordered visit on this audit's one-market holders. A skipped
    # portfolio has no position and its contributions are zero.
    h,m = a.h,a.m
    b = chain.run("walk_call_book",c.p,dict(rise=rise,fall=fall),
            dict(gain=h.gain,owed=m.owed,lock=h.lock,due=0,used=0))
    x = chain.run("walk_call_collect",c.m,dict(amount=b.used),
            dict(pool=m.pool,cross=m.cross,lent=m.lent))
    # Winding status precludes an advance. Use the actual post-collection
    # loan and outstanding book from that very market.
    y = chain.run("walk_call_pay",c.m,dict(status=m.status,ceiling=c.limit,ceiling_high=0),
            dict(pool=x.pool,cross=x.cross,lent=x.lent,owed=b.owed,gain=b.gain,paid=0))
    net = h.gain+least(rise,MAX-m.owed)-fall
    loss = excess(0,net)
    chain.cut("one book, one collection, no winding advance",
        words(y.pool,y.cross,y.lent,y.gain,y.owed,b.lock,b.due,b.used),
        y.gain==excess(net,0),y.owed==c.suffix["owed"]+y.gain,y.paid==0,
        b.used+b.due==loss,b.lock+b.used==h.lock,
        z.Implies(b.due>0,z.And(h.side!=0,b.lock==0,y.gain==0)),
        y.pool+y.cross==m.pool+m.cross+b.used,y.pool>=m.pool,y.cross>=m.cross,
        y.cross+y.lent==m.cross+m.lent,z.Or(y.pool==0,y.lent==0))
    look = chain.run("walk_call_look",c.p,dict(left=b.lock,margin=mm,paid=y.paid,due=b.due),
        dict(free=h.cash,debt=0,kept=0))
    choose = chain.run("exit_route",c.p,dict(gross=look.free,debt=look.debt,
        occupied=bit(z.Or(h.side!=0,h.gain!=0)),side=h.side,gain=h.gain,slot=c.j),
        dict(walk=0,clear=0,claim=0,wire=0))
    gate = chain.run("walk_call_gate",c.p,dict(tag=choose.walk),
        dict(free=look.free,debt=look.debt,spare=0,previous=0))
    op12 = choose.walk==12
    step = chain.run("walk_call_step",c.p,dict(due=b.due,kept=look.kept,margin=mm),
        dict(free=gate.free,spare=gate.spare,missing=0,lock=0,pool=y.pool,cross=y.cross,lent=y.lent))
    chain.cut("10 or 12 selected from the same debt",z.Or(choose.walk==10,op12),
        words(step.pool,step.cross,step.lent,step.lock,step.missing,step.spare),
        op12==(step.missing>0),z.Implies(op12,z.And(step.lock==0,y.gain==0,h.side!=0)),
        step.lock>=least(b.lock,mm),step.lock<=mm,
        z.Implies(op12,step.spare==0),z.Implies(h.side==0,step.lock==0),
        step.pool>=m.pool,step.cross>=m.cross,step.cross+step.lent==m.cross+m.lent,
        z.Or(step.pool==0,step.lent==0),
        step.pool+step.cross+step.lock+step.spare==m.pool+m.cross+h.money(),
        h.money()<=step.lock+step.spare+loss)
    # A winding market cannot take a thin lock. Its only actual trigger
    # for the chosen operation 12 is missing debt.
    u = chain.run("walk_call_trigger",c.m,dict(missing=step.missing,unpaid=y.gain,
        locked=step.lock,threshold=0,status=m.status,mark=0,side=h.side,age=0,elapsed=0),
        dict(attempt=0,thin=0),when=op12)
    raw = z.If(h.side==1,m.longs,m.shorts)
    q = chain.run("walk_call_close",c.m,dict(attempt=u.attempt,missing=step.missing,
        stake=step.lock,mark=0,elapsed=0,age=0,had=had,converted=converted,raw=raw,units=h.units),
        dict(state=m.status,pool=step.pool,cross=step.cross,lent=step.lent,
             buffer=m.buffer,legs=m.legs,closed=0),when=op12)
    gone = q.closed>0
    row = chain.run("walk_call_row",c.p,dict(gone=bit(gone),side=h.side,units=h.units),
         dict(entry=index,unpaid=y.gain,mm=mm,im=im,lock=step.lock,cleared=0))
    tag = choose.walk
    fields = {name+str(j):z.If(c.j==j,value,0)
              for name,value in (("m",row.mm),("i",row.im),("l",row.lock)) for j in range(8)}
    total = chain.run("walk_call_totals",c.p,
        dict(tag=tag,spare=z.If(op12,q.closed,step.spare),**fields),
        dict(capital=h.cash,locked=h.lock,mm=h.mm,im=h.im,bankrupt=h.flag))
    h1 = Holder(total.capital,total.locked,row.unpaid,z.If(gone,0,h.side),
        z.If(gone,0,h.units),total.mm,total.im,row.entry,total.bankrupt)
    m1 = replace(m,status=q.state,pool=q.pool,cross=q.cross,lent=q.lent,buffer=q.buffer,
          legs=q.legs,owed=y.owed,longs=m.longs-z.If(z.And(gone,h.side==1),h.units,0),
          shorts=m.shorts-z.If(z.And(gone,h.side==2),h.units,0))
    out = replace(a,h=h1,m=m1)
    chain.cut("actual closure, physical row, and unspent cash",inv(c,out),gone==op12,
        h1.gain==y.gain,h1.lock==step.lock,m1.status==1,
        h1.cash==step.spare,m1.pool>=m.pool,m1.cross>=m.cross,
        m1.cross+m1.lent==m.cross+m.lent,
        z.Implies(m1.buffer<m.buffer,m1.legs<m.legs),
        z.Implies(h1.side!=0,z.And(h1.entry==index,h1.mm==mm)),
        h.money()<=h1.money()+loss,vault(chain,c,a,out))
    tracked(chain,c,a,out,y.gain,loss)
    return out,loss


def clear(chain,c,a,interest):
    h,m = a.h,a.m
    op = h.side!=0
    x = chain.run("exit_clear",c.p,dict(status=m.status,interest=interest),
        dict(capital=h.cash,total=h.lock,locked=h.lock,gain=h.gain,units=h.units,legs=m.legs),when=op)
    row = replace(h,cash=x.capital,lock=x.total,gain=x.gain,units=x.units,
                  side=Z,mm=Z,im=Z,entry=Z)
    next_m = replace(m,legs=x.legs,longs=m.longs-z.If(h.side==1,h.units,0),
                     shorts=m.shorts-z.If(h.side==2,h.units,0))
    b = replace(a,m=next_m,h=row)
    chain.cut("13 takes only the actual survivor",inv(c,b),row.flat(),x.locked==0,
        row.gain==h.gain,row.money()==h.money(),vault(chain,c,a,b))
    tracked(chain,c,a,b,h.gain,Z)
    return b


def exchange(chain,c,a,b):
    # Rotate the focus from the processed portfolio to any other member
    # of the remaining list. The next call reads the previous stores,
    # not a new pre-market or a freshly selected vault. The outgoing
    # head moves back into the complement at its NEW value. Prefix
    # lengths, individual gains and the common membership are unbounded
    # except for the checked machine-word capacities.
    from copy import copy
    q = z.Int("next_portfolio")
    other = Holder(*(z.Int("next_"+f) for f in Holder.__annotations__))
    picked = z.Bool("next_in_group")
    old,updated = contributions(other),contributions(b.h)
    # A different head and a common untouched tail decompose the initial
    # finite set. Raw units and active counts use Counted. Unpaid gains
    # use only the bound supplied by Sane.
    tail = z.And(keys(q),q!=c.p,q!=c.m,other.valid(),other.money()<=c.rest,
        *(z.And(v<=c.suffix[k],
                z.If(picked,v,0)<=c.group[k],
                c.group[k]-z.If(picked,v,0)<=c.suffix[k]-v)
          for k,v in old.items()))
    next_c = copy(c)
    next_c.p,next_c.chosen = q,picked
    next_c.rest = c.rest-other.money()+b.h.money()
    next_c.suffix = {k:c.suffix[k]-v+updated[k] for k,v in old.items()}
    next_c.group = {k:c.group[k]-z.If(picked,v,0)+z.If(c.chosen,updated[k],0)
                    for k,v in old.items()}
    nxt = replace(b,h=other)
    eq = z.And(*(next_c.group[k]+z.If(picked,v,0)==
                 c.group[k]+z.If(c.chosen,updated[k],0) for k,v in old.items()))
    # Compose with the same protected threshold in the induction
    # hypothesis. Rotation is not an additional instruction or charge.
    ticket = chain.tickets["group"]
    amount = next_c.group["owed"]+z.If(picked,other.gain,0)
    next_backed = least(nxt.m.funds(c.limit),amount)
    prove("History joint next holder enters with the stored market and current tally",
        z.And(*chain.facts,tail),z.And(eq,inv(next_c,nxt),next_c.valid(),
          nxt.stock()+next_c.rest==b.stock()+c.rest,
          next_backed==ticket[2],
          z.Implies(ticket[-1],ticket[0]<=next_backed+ticket[1])),
          timeout_ms=60_000)
    # An arbitrary watched word of the actual outgoing portfolio is
    # still present after the next writer. All other portfolios retain
    # their own earlier fields until they become the next head.
    data = z.Array("holder_fields",z.IntSort(),z.IntSort())
    i = z.Int("watched_portfolio")
    for field in ("cash","gain","lock","units","side"):
        before = getattr(a.h,field)
        post = getattr(b.h,field)
        onward = z.Store(data,c.p,post)
        prove("History joint untouched suffix "+field,z.And(keys(q,i),q!=c.p,
              data[c.p]==before,data[q]==getattr(other,field)),z.And(
              onward[q]==getattr(other,field),onward[c.p]==post,
              z.Implies(i!=c.p,onward[i]==data[i])),"QF_AUFLIA")


def resolve(chain,c,s):
    # Only the empty directional suffix is needed. Flat claims, and
    # totalPosPnl that exceeds their sum, must not be erased by the fold.
    m = s.m
    done = z.And(*(c.suffix[k]==0 for k in ("longs","shorts","legs")))
    # This is the end constructor of the holder induction. Empty raw
    # sides force zero OI on both sides by the reached Limits facts.
    chain.facts.append(done)
    r = chain.run("resolve_ratio",c.m,dict(tag=16,role_count=1,ix_bytes=1,
        market_bytes=472,market_rent=c.rent,is_writable=1,is_owned=1,marker=MKTP,
        slot=c.later,oi_long=0,oi_short=0,basis_long=m.longs,basis_short=m.shorts,
        positions=m.legs,**c.tags),dict(status=m.status,wind_down_slot=m.since,
        gains=m.owed,lent=m.lent,numerator=m.numerator,denominator=m.denominator,
        pool=m.pool,cross=m.cross,buffer=m.buffer,rewards=m.rewards))
    book = replace(m,status=r.status,since=r.wind_down_slot,owed=r.gains,lent=r.lent,
            numerator=r.numerator,denominator=r.denominator,pool=r.pool,cross=r.cross,
            rewards=r.rewards,buffer=r.buffer)
    out = replace(s,m=book)
    chain.cut("16 consumes the exhausted suffix and ends StillLive",
        inv(c,out),r.status==2,r.gains==m.owed,r.denominator==m.owed,
        r.numerator==least(m.pool,m.owed),r.numerator<=r.pool,
        vault(chain,c,s,out))
    return out


def bind_share(chain,project,s):
    # Instantiate the product bound directly on this resolution. Both
    # endpoints of the affine interval follow from division, including
    # the no-claim case. No premise about any post-claim balance.
    g,n,d,p = z.Ints("share_gain share_num share_den share_pool")
    domain = z.And(0<=g,g<=d,0<=n,n<=d,n<=p)
    def interval(q):
        return z.And(0<=q,q<=g,q<=p,z.Implies(d==0,q==0))
    exact = fixed_share(project,s.h.gain,s.m)
    terms = ((g,s.h.gain),(n,s.m.numerator),(d,s.m.denominator),(p,s.m.pool))
    expr = z.If(d==0,0,(g*n)/d)
    require(z.eq(z.substitute(expr,*terms),exact),"wrong native division")
    prove("History joint floor from resolution",domain,interval(expr),
          "QF_NIA",timeout_ms=60_000)
    chain.cut("resolved records supply the division domain",z.substitute(domain,*terms))
    pay = z.FreshInt("euclidean_share")
    consequence = z.substitute(interval(pay),*terms)
    require(z.eq(z.substitute(consequence,(pay,exact)),z.substitute(interval(expr),*terms)),
            "wrong specialized division bound")
    chain.binding = pay,exact
    chain.facts.append(consequence)
    return pay


def collect(chain,c,s,pay):
    # Resolve.Covered gives the interval for this exact Euclidean share.
    # A missing position contributes zero and performs no instruction.
    m,h = s.m,s.h
    yes = h.gain>0
    a = chain.run("claim_settle",c.m,
        dict(tag=17,slot=c.j,portfolio_bytes=904,portfolio_rent=c.p_rent,market_rent=c.rent,
          market_marker=MKTP,portfolio_marker=PFLO,status=m.status,
          market_dex=c.dex,portfolio_dex=c.dex,active=bit(yes),side=h.side,row_market=c.m,
          basis=h.units,locked=h.lock,gain=h.gain,denominator=m.denominator,
          quotient_low=pay,quotient_high=0,**c.tags),
        dict(capital=h.cash,gains=m.owed,pool=m.pool,cross=m.cross,buffer=m.buffer,
             rewards=m.rewards),when=yes)
    cleared = chain.run("exit_path_claim",c.p,dict(slot=c.j,share=pay),
        dict(capital=h.cash,gain=h.gain,total=m.owed),when=yes)
    after = replace(m,owed=a.gains,pool=a.pool,cross=a.cross,buffer=a.buffer,rewards=a.rewards)
    row = replace(h,cash=a.capital,gain=cleared.gain)
    out = replace(s,h=row,m=after)
    chain.cut("17 from the same pool and flat position",
        inv(c,out),a.capital==cleared.capital,a.gains==cleared.total,a.gains==c.suffix["owed"],
        a.pool==z.If(z.And(yes,m.owed==h.gain),0,m.pool-pay),
        row.flat(),row.gain==0,row.cash==h.cash+pay,vault(chain,c,s,out))
    return out


def withdraw(chain,c,a,d,word):
    h = a.h
    asking = h.cash>0
    x = chain.run("withdraw_margin",c.p,
        dict(tag=d.data[0],request=word,signature=1,dex_rent=c.dex_sol,
             portfolio_rent=c.p_rent,destination_rent=c.dest_sol,vault_rent=c.sol,
             dex_marker=1480934480,portfolio_marker=PFLO,exchange=c.dex,
             portfolio_dex=c.dex,trader=c.owner,quote=c.mint,mint=d.metas[4][0],
             reserve=c.box,vault_address=d.metas[5][0]),
        dict(capital=h.cash,locked=h.lock,initial=h.im,bankrupt=h.flag,vault=a.vault,
             received=a.receipt),when=asking,signer=("authority",d.sg[0]))
    row = replace(h,cash=x.capital,lock=x.locked,im=x.initial,flag=x.bankrupt)
    b = replace(a,h=row,vault=x.vault,receipt=x.received)
    chain.cut("7 at the same capital, vault and destination",
        inv(c,b),row.money()==0,row.money()>=row.im,
        row.flag==z.If(asking,0,h.flag),b.receipt==a.receipt+h.cash,
        b.receipt+b.vault==a.receipt+a.vault,b.vault+h.cash==a.vault,
        vault(chain,c,a,b))
    return b


def route(project,native):
    from copy import copy
    c = Context()
    c.dex_sol,c.dest_sol,c.premium = z.Ints("dex_sol destination_sol premium_at")
    h = Holder(*(z.Int("holder_"+f) for f in Holder.__annotations__))
    m = Market(*(z.Int("market_"+f) for f in Market.__annotations__))
    s = State(h,m,*z.Ints("vault_tokens first_receipt"))
    last,age = z.Ints("last age")
    rise,fall,index,mm,im,had,converted = z.Ints("rise fall index mm im oi converted")
    d,wire,roles = payment(c.pid,c.later,c.dex,c.p,c.owner,c.to,c.mint,c.box,c.token)
    # DeadMarket and the two scheduling alternatives. The inductive
    # step includes an already-winding input, including one from the
    # immediately preceding holder at this same later slot.
    clock = z.And(m.status<=1,words(c.premium,last,age),c.premium<=c.now,
            z.Implies(m.status==0,last+age<c.now),
            z.Implies(m.status==1,m.since<=c.now),
            z.Or(c.now<c.later,z.And(m.status==1,m.since<c.now)))
    cuts = z.And(words(rise,fall,index,mm,im,had,converted),mm<=2**57,im<=2**57,
            z.Or(rise==0,fall==0),converted<=had,
            had<=z.If(h.side==1,m.longs,m.shorts),
            z.Implies(h.side==0,z.And(mm==0,im==0)),
            z.Implies(z.Or(h.side==0,h.entry==index),z.And(rise==0,fall==0)))
    receive = z.And(roles,words(c.dex_sol,c.dest_sol),c.dex_sol>0,c.dest_sol>0,
                    s.receipt+s.vault<=MAX)
    chain = Chain(native,z.And(c.valid(),inv(c,s),clock,cuts,receive))
    first = start(chain,c,s,last,age)
    visited,loss = settle(chain,c,first,rise,fall,index,mm,im,had,converted)
    cleared = clear(chain,c,visited,had)
    chain.cut("clearing retains each newly booked gain",
        h.money()<=cleared.h.cash+loss,
        cleared.m.owed+h.gain==m.owed+cleared.h.gain,
        z.Implies(m.owed+rise<=MAX,cleared.h.gain==excess(h.gain+rise,fall)))
    exchange(chain,c,s,cleared)
    resolved = resolve(chain,c,cleared)
    # At a subsequent claim the fixed numerator and denominator do
    # not change. The original head can be served first. For a tail,
    # current_exit_join.arithmetic carries Covered through each payout.
    pay = bind_share(chain,project,resolved)
    claimed = collect(chain,c,resolved,pay)
    # Arbitrary earlier leavers. Their payments exhaust only their
    # disjoint part of rest. They can all name the same destination.
    spent,here = z.Ints("previous_withdrawals repeated_credits")
    chain.facts.append(z.And(0<=here,here<=spent,spent<=c.rest))
    before = replace(claimed,vault=claimed.vault-spent,receipt=claimed.receipt+here)
    rotated = copy(c)
    rotated.rest = c.rest-spent
    chain.cut("withdrawal prefix keeps a common destination and exact capacity",
              before.receipt+before.vault<=MAX,inv(rotated,before))
    end = withdraw(chain,rotated,before,d,wire)
    final = z.And(h.money()+pay<=end.receipt-s.receipt-here+loss,
        end.receipt==s.receipt+here+claimed.h.money(),
        end.vault+spent+claimed.h.money()==s.vault,
        claimed.h.cash==cleared.h.cash+pay,claimed.h.gain==0,
        end.h.flat(),end.h.money()==0)
    chain.cut("original money through liquidation, release and ALL",final)
    require(not chain.guards and not chain.defs,"unproved trailing call")
    return chain.steps


def verify(project,history):
    native = Native(project,history)
    specs = {}
    for name in ("sane_history","sane_link","booked","tallied","withdraw","exit_join"):
        report = json.loads((project/("current-"+name+".json")).read_bytes())
        source = report.get("source_sha256",{})
        if name=="withdraw":
            require(source==native.hashes["7"],"withdraw source")
        elif isinstance(source,dict):
            for key,digest in source.items():
                require(history["selectors"][key]["source_sha256"]==digest,
                        "history source mismatch "+name+" "+key)
        for spec in report["contracts"]:
            file = spec["file"]
            require(spec["verification"]["status"]=="proved" and
                    spec["verification"]["accepting_paths"],"missing native proof "+file)
            native.checked[file] = name,spec["sha256"]
            specs[file] = spec
    arithmetic()
    used = route(project,native)
    contracts = [spec for file,spec in specs.items() if file in native.used]
    require({n+".root" for n in ("sane_history_vault","sane_history_step",
          "sane_history_frame","booked_tally","booked_position","buffer_floor",
          "withdraw_margin","resolve_ratio","claim_settle")}<=native.used.keys(),
          "incomplete joint transition")
    return dict(scope=__doc__,contracts=contracts,uses=native.used,ordered_calls=used,
         targets=[KEEPS,STAYS,LOCK,BUFFER,GAINS,"Withdraw.LeavesTheInitialMargin",
                  "Exit.EverybodyLeavesADeadMarket"],source_sha256=native.hashes,
         history_proved=False,formal_equivalence=False)
