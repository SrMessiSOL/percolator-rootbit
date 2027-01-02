"""PortfolioText.OneOfThemWorks on the loaded, ordered eight-slot model.

Use the caller's permutation to index the positions in increasing market
order. A single set of source expressions supplies the economic fields on
both visits. Integer names introduced in the proof denote exact terms, never
guesses for the outcome of a guard. Each consumer cites checked predecessor
facts. The two pass proof includes empty and sparse portfolios, debt above
the word limit, earlier clears and every physical reduction column.

Assume the decoded projections of Sane, DexOf, PortfolioOf and VaultCovers,
the ordered permutation, writable records and one-byte instruction of the
audit. As in current_walk_witness, assume correct identity, lookup and word
primitives, a stable clock and exact widened products and Euclidean division.
The wide cuts are overapproximated after proving their range lemmas. No
claim about arbitrary histories, raw loaders, compilation or execution.
"""
from hashlib import sha256
import json
from types import SimpleNamespace

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
import current_walk_call as call
import current_walk_witness as wit
from current_walk_witness import CAP, NOTIONAL, OI, RAW, at
from rootbit_observations import observations
from source_market import fits
import source_walk as walk
from walk_call_composition import Builder, Word, variables

Z = z.IntVal(0)
ONE = z.IntVal(1)


class Proof:
    """Small forward proof ledger. Only data premises and definitions
    introduce facts without a solver call. Every implication is checked,
    or reused modulo a simultaneous renaming of its integer constants.
    """
    def __init__(self,rules,cache):
        self.rules,self.cache = rules,cache
        self.facts,self.guards,self.defs = {},[],{}
        self.steps = 0

    def add(self,expr):
        self.facts[expr.get_id()] = expr
        return expr

    def known(self,*facts):
        for f in facts:
            require(f.get_id() in self.facts,"unproved predecessor")

    def let(self,expr):
        require(z.is_int(expr),"only scalar definitions")
        name = z.FreshInt("value")
        self.defs[name.get_id()] = expr
        return name,self.add(name==expr)

    def infer(self,label,using,*claims):
        self.known(*using)
        lhs,rhs = z.And(*using),z.And(*claims)
        names = variables(lhs,rhs)
        bindings = [(v,z.Int("arg_"+str(i))) for i,v in enumerate(names.values())]
        a,b = (z.substitute(x,*bindings) if bindings else x for x in (lhs,rhs))
        key = (a.get_id(),b.get_id())
        if key not in self.cache:
            prove("Portfolio total "+label,a,b)
            # Hold the ASTs, since Z3 can recycle collected identifiers.
            self.cache[key] = a,b
        self.steps += 1
        for c in claims:
            self.add(c)
        return claims[0]

    def use(self,name,using,**inputs):
        guard,post = at(self.rules,name,**inputs)
        self.guards.append(self.infer(name+" total",using,guard))
        fields,definitions = {},[]
        for k,t in post.items():
            fields[k],eq = self.let(t)
            definitions.append(eq)
        return SimpleNamespace(**fields),definitions


def settled(g,i,count):
    # Sane on this portfolio alone bounds each nonnegative summand.
    # The unused suffix is padded by zero contributions. The arbitrary
    # remaining dummy record fields are never a required account.
    def ints(names):
        return z.Ints(" ".join("m"+str(i)+"_"+x for x in names.split()))
    side,units,index,lock,gain,owed,legs = ints("side units index lock gain owed legs")
    status,mark,last,age,since = ints("status mark last age since")
    pool,cross,lent,buffer = ints("pool cross lent buffer")
    had,own,opposite,other = ints("had own opposite other")
    minimum,rise,fall,contracts,closed = ints("minimum rise fall contracts closed")
    value,ms,is_,ceiling,threshold = ints("value mm_share im_share ceiling threshold")
    # These are precisely the projections proved for the wide source
    # sites in wide_moves, wide_limits and the singleton heldIn lemma.
    leg = g.add(z.And(words(lock,gain,owed,units,index,legs),gain<=owed,
        0<=side,side<=2,(side==0)==(units==0),z.Implies(side!=0,legs>0),
        z.Implies(side==0,lock==0)))
    price = g.add(z.And(fits(status,1),words(mark,last,age,since)))
    amounts = g.add(words(pool,cross,lent,buffer))
    sizes = g.add(z.And(words(had,own,opposite,other,minimum),units<=own,had<=own,
        had<=OI,own<=RAW,0<minimum,minimum<=NOTIONAL))
    move = g.add(z.And(words(rise,fall),z.Or(rise==0,fall==0),
                         z.Implies(units==0,z.And(rise==0,fall==0))))
    cuts = g.add(z.And(words(contracts,closed,value,ms,is_,ceiling,threshold),
        contracts<=had,closed<=had,value<=NOTIONAL,ms<=NOTIONAL,is_<=NOTIONAL))
    padded = g.add(z.Implies(i>=count,z.And(side==0,gain==0,pool==0,cross==0,buffer==0)))
    cost,costdef = g.let(lock+pool+cross+buffer)
    return SimpleNamespace(i=i,count=count,side=side,units=units,index=index,lock=lock,
        gain=gain,owed=owed,legs=legs,status=status,mark=mark,last=last,age=age,since=since,
        pool=pool,cross=cross,lent=lent,buffer=buffer,had=had,own=own,opposite=opposite,
        other=other,minimum=minimum,rise=rise,fall=fall,contracts=contracts,closed=closed,
        value=value,ms=ms,is_=is_,ceiling=ceiling,threshold=threshold,leg=leg,price=price,
        amounts=amounts,sizes=sizes,move=move,cuts=cuts,padded=padded,cost=cost,costdef=costdef)


def settle(g,r,budget):
    # Signed resultOf and payable are the audit expressions on the input
    # record. Sane makes the larger prior gain equal to the market total.
    net = r.gain+least(r.rise,MAX-r.owed)-r.fall
    gain = walk.excess(net,0)
    loss = walk.excess(Z,net)
    due,ddef = g.let(walk.excess(loss,r.lock))
    left = walk.excess(r.lock,loss)
    cushion = z.If(r.own<=r.had,0,(r.contracts+1999999)/2000000)
    margin = z.If(r.units==0,0,wit.maximum(r.ms+cushion,r.minimum))
    owed = r.owed-r.gain+gain
    funds = r.pool+least(r.cross,walk.excess(r.ceiling,r.lent))
    payable = z.If(r.status!=0,0,z.If(owed<=funds,gain,walk.excess(r.pool,owed-gain)))
    credit,cdef = g.let(left-least(left,margin)+payable)

    b,db = g.use("book",[r.leg,r.move],rise=r.rise,fall=r.fall,gain=r.gain,
                  owed=r.owed,locked=r.lock)
    booked = g.infer("audit result and debt",[r.leg,r.move,ddef,*db],
        z.And(words(b.gain,b.owed,b.lock,b.used,b.due),b.gain==gain,b.owed==owed,
              b.gain<=b.owed,b.lock==left,b.used+b.lock==r.lock,b.due==due,
              z.Implies(b.used>0,b.gain==0),z.Implies(due>0,r.side!=0)))
    short = g.infer("debt needs a side",[booked],z.And(words(due),z.Implies(due>0,r.side!=0)))
    charge = g.infer("lock funds",[booked],z.And(words(b.lock,b.used),b.used+b.lock==r.lock))
    before = [r.amounts,r.costdef,budget,charge]
    c,dc = g.use("collect",before,pool=r.pool,cross=r.cross,lent=r.lent,used=b.used)
    collected = g.infer("market after lock",[*before,*dc],z.And(
        words(c.pool,c.cross,c.lent),c.pool+c.cross==r.pool+r.cross+b.used,
        z.Implies(b.used==0,z.And(c.pool==r.pool,c.cross==r.cross,c.lent==r.lent))))
    available = g.infer("ready to pay",[collected,charge,r.amounts,r.costdef,budget,booked],
        z.And(words(b.gain,b.owed,c.pool,c.cross,c.lent),b.gain<=b.owed,c.pool+c.cross<MAX))
    p,dp = g.use("pay",[available,r.price,r.cuts],pool=c.pool,cross=c.cross,lent=c.lent,
        gain=b.gain,owed=b.owed,status=r.status,ceiling_low=r.ceiling,ceiling_high=Z)
    after = g.infer("after payment",[available,r.price,r.cuts,*dp],z.And(
        words(p.paid,p.gain,p.pool,p.cross,p.lent),p.pool+p.cross+p.paid==c.pool+c.cross,
        p.paid==z.If(r.status!=0,0,z.If(b.owed<=c.pool+least(c.cross,
            walk.excess(r.ceiling,c.lent)),b.gain,walk.excess(c.pool,b.owed-b.gain)))))
    same = g.infer("audit payable",[booked,collected,after,r.amounts],p.paid==payable)
    args = dict(units=r.units,basis=r.own,oi=r.had,contracts=r.contracts,minimum=r.minimum,
                value_high=Z,value_low=r.value,share_high=Z)
    margins = []
    for which,share in (("mm",r.ms),("im",r.is_)):
        m,dm = g.use(which,[r.leg,r.sizes,r.cuts],**args,share_low=share)
        margins.append(m.margin)
        g.infer(which+" output",[r.leg,r.sizes,r.cuts,*dm],z.And(
            words(m.margin),m.margin<=CAP,
            m.margin==z.If(r.units==0,0,wit.maximum(share+cushion,r.minimum))))
    mm,im = margins
    def exact(v,s):
        return z.And(words(v),v<=CAP,
            v==z.If(r.units==0,0,wit.maximum(s+cushion,r.minimum)))
    mm_ok,im_ok = exact(mm,r.ms),exact(im,r.is_)
    g.known(mm_ok,im_ok)
    # Kept on replay is calculated with zero accumulators by Builder.visit.
    # No field depending on the previous market is reused in this replay.
    split = g.infer("audit credit and retained lock",[booked,same,mm_ok,cdef],
                    credit==b.lock-least(b.lock,mm)+p.paid)
    reserve,rdef = g.let(p.pool+p.cross+r.buffer+least(b.lock,mm))
    economy = g.infer("one settled position",
        [after,charge,collected,mm_ok,r.amounts,budget,r.costdef,split,rdef],
        z.And(words(b.lock,p.paid,credit,reserve),credit+reserve==r.cost,
              credit==b.lock-least(b.lock,mm)+p.paid))
    partition = g.infer("position partition",[economy],z.And(words(credit,reserve),
                                                          credit+reserve==r.cost))
    absent = g.infer("zero padded suffix",[partition,r.costdef,short,r.padded,r.leg],
        z.Implies(r.i>=r.count,z.And(credit==0,due==0,reserve==0)))
    outputs = g.infer("settled fields",[economy,after,mm_ok,im_ok,rdef],
        z.And(words(p.pool,p.cross,p.lent,p.gain,mm,im),
              mm<=CAP,im<=CAP,reserve==p.pool+p.cross+r.buffer+least(b.lock,mm)))
    carry = g.infer("look inputs",[economy,outputs,short,booked],z.And(
        words(b.lock,mm,p.paid,b.due,credit),b.due==due,credit==b.lock-least(b.lock,mm)+p.paid))
    return SimpleNamespace(r=r,b=b,p=p,mm=mm,im=im,due=due,credit=credit,reserve=reserve,
        partition=partition,absent=absent,short=short,outputs=outputs,carry=carry)


def replay(g,q,tag,now,clock,free,spare,carry,room,oracle):
    r = q.r
    # Earlier writes cannot change this market's matching row. All
    # common arithmetic uses precisely the first-pass input assignment.
    # Reapply the same five guards to check sharing, then run the pure
    # look calculation with reset accumulators as in Builder.visit.
    g.known(*q.shared)
    look,dl = g.use("look",[q.carry],left=q.b.lock,mm=q.mm,paid=q.p.paid,
                    due=q.b.due,free=Z,debt=Z)
    kept = g.infer("second retained lock",[q.carry,*dl],z.And(
        words(look.kept),look.kept==least(q.b.lock,q.mm),look.kept<=q.mm))
    ready = g.infer("second visit funded",[carry,kept,room,q.outputs,q.carry,r.amounts],
        z.And(words(free,spare,q.b.due,look.kept,q.mm,q.p.pool,q.p.cross,q.p.lent,r.buffer),
              look.kept<=q.mm,q.mm<=CAP,free+q.p.pool+q.p.cross+r.buffer+look.kept<MAX))
    step,ds = g.use("step",[ready],free=free,spare=spare,due=q.b.due,
        kept=look.kept,mm=q.mm,pool=q.p.pool,cross=q.p.cross,lent=q.p.lent)
    result = g.infer("same cost, same charge",[ready,q.carry,*ds],z.And(
        words(step.free,step.missing,step.lock,step.pool,step.cross,step.lent,step.spare),
        step.free==walk.excess(free,q.due),step.missing==walk.excess(q.due,free),
        step.lock<=q.mm,step.spare<=spare,step.pool+step.cross+r.buffer+
        (step.lock if tag==12 else look.kept)<MAX))
    gone = Z
    next_spare = step.spare
    handoff = [result]
    if tag==12:
        clause = g.infer("Broke gives the oracle condition",
            [clock,r.leg,r.price,r.cuts,q.outputs,q.short,result,oracle,carry],
            z.And(fits(r.status,1),fits(r.side,1),words(r.mark,now,r.last,r.age,r.threshold,
                  step.lock,q.p.gain,step.missing),z.Implies(step.missing>0,z.And(
                  r.side!=0,z.Or(r.status==1,z.And(r.status==0,r.mark>0,now<=r.last+r.age))))))
        inputs = dict(status=r.status,mark=r.mark,now=now,last=r.last,age=r.age,
            threshold=r.threshold,missing=step.missing,side=r.side,lock=step.lock,unpaid=q.p.gain)
        trig,dt = g.use("trigger",[clause],**inputs)
        trigger = g.infer("attempt supply",[clause,*dt],z.And(
            z.Or(trig.attempt==0,trig.attempt==1),
            z.Implies(trig.attempt==1,z.And(r.side!=0,
                z.Or(r.status==1,z.And(r.status==0,r.mark>0,now<=r.last+r.age)))),
            z.Implies(z.And(trig.attempt==1,step.missing==0),r.status==0)))
        inputs.update(attempt=trig.attempt,units=r.units,since=r.since,index=r.index,
            had=r.had,own=r.own,opposite=r.opposite,other=r.other,buffer=r.buffer,legs=r.legs,
            closed=r.closed,mm=q.mm,im=q.im,cross=step.cross,pool=step.pool,lent=step.lent,
            free=step.free,n=spare)
        needs = [clause,trigger,result,r.leg,r.sizes,r.cuts,r.amounts,r.price,q.outputs,carry]
        close,dc = g.use("close",needs,**inputs)
        increased = g.infer("closure count",[*needs,*dc],
                            z.And(close.closed>=spare,close.closed<=spare+1))
        gone = call.bit(close.closed>spare)
        next_spare = close.closed
        handoff.append(increased)
    row,dr = g.use("row",[result,q.outputs,r.leg],side=r.side,units=r.units,
        lock=step.lock,unpaid=q.p.gain,gone=gone,index=r.index,mm=q.mm,im=q.im)
    bound = g.infer("written column bounds",[result,q.outputs,*dr],z.And(
        words(row.mm,row.im,row.lock),row.mm<=CAP,row.im<=CAP,row.lock<=CAP))
    return step.free,next_spare,handoff,bound,row


def placed(g,slots,flags,dex,count,initial):
    """Specialize visit to each of the eight logical positions.

    The audit permutation supplies the physical slot of each live rank.
    No order is required of the physical slots. Unused suffix ranks have
    no account, lookup or store. Each payload field of the selected slot
    is the same symbol that enters the economic calculation.
    """
    ids,keys,ordered,targets,rents,places = (z.IntVector(name,8) for name in
        ("wire_id","wire_key","ordered_id","ordered_key","market_rent","place"))
    layout = g.add(z.And(words(*ids),*(fits(k,32) for k in keys)))
    prev = Z
    locations,certs = [],[]
    for i,r in enumerate(slots):
        live,j = i<count,places[i]
        sought,target,rent = ordered[i],targets[i],rents[i]
        # Ordered with the matching market key at each permuted row.
        present = g.add(z.Implies(live,z.And(words(prev,sought,rent),fits(target,32),
            rent>0,sought>prev,0<=j,j<8,
            *[z.And(z.And(flags[k]!=0,ids[k]==sought)==(j==k),
                    z.Implies(j==k,keys[k]==target)) for k in range(8)])))
        values = dict(dex=dex,previous=prev,rent=rent,marker=z.IntVal(1347701581),
                      linked=dex,sought=sought,target=target)
        for name,column in (("active",flags),("id",ids),("key",keys)):
            values.update({str(t):v for t,v in zip(z.IntVector(name,8),column,strict=True)})
        ok,cursor = at(g.rules,"visit",**values)
        offset,defn = g.let(z.If(live,cursor["offset"],-96))
        position = g.infer("ordered visit",[initial,layout,present,defn],z.And(
            offset==z.If(live,96*j,-96),
            z.Implies(live,z.And(ok,cursor["previous"]==sought,0<=j,j<8))))
        g.guards.append(position)
        locations.append(offset)
        certs.append(position)
        prev = sought
    physical = {name:z.IntVector("input_"+name,8) for name in ("side","units","gain","lock")}
    for i,r in enumerate(slots):
        # Sane names just this position. An earlier close leaves the
        # selected field unchanged by physical()'s sibling store lemma.
        for name,fields in physical.items():
            select = lambda off:z.Sum([z.If(off==96*j,x,0) for j,x in enumerate(fields)])
            same = g.add(z.Implies(i<count,getattr(r,name)==select(96*places[i])))
            g.infer("economic row read",[certs[i],same],
                    z.Implies(i<count,select(locations[i])==getattr(r,name)))
    # The other direction of the permutation. Inactive rows are not
    # selected. For an active slot exactly one rank supplies its store.
    for j in range(8):
        hits = [call.bit(z.And(i<count,places[i]==j)) for i in range(8)]
        once = g.add(z.Sum(hits)==call.bit(flags[j]!=0))
        observed = [call.bit(off==96*j) for off in locations]
        pieces = [g.infer("slot selection",[certs[i]],a==b)
                  for i,(a,b) in enumerate(zip(hits,observed,strict=True))]
        g.infer("exactly one physical write",[once,*pieces],
                z.Sum(observed)==call.bit(flags[j]!=0))
    return locations


def write_columns(g,rows,bounds,locations):
    # A nonselected slot keeps its three zeros from SumsExact. Select
    # actual replacement words in physical order, including full erasure.
    columns,proved = {},[]
    for j in range(8):
        values = []
        for base,name in ((208,"mm"),(216,"im"),(224,"lock")):
            value = Z
            for row,offset in zip(rows,locations,strict=True):
                value = z.If(offset==96*j,getattr(row,name),value)
            field,definition = g.let(value)
            columns[str(z.IntVector("column_"+str(base),8)[j])] = field
            values.append(g.infer("physical column cap",[*bounds,definition],
                                  z.And(words(field),field<=CAP)))
        proved.extend(values)
    return columns,proved


def passes(project,rules,tag,cache):
    g = Proof(rules,cache)
    count,capital,vault,now = z.Ints("length_of_list initial_free vault_tokens current_slot")
    clock = g.add(words(now))
    slots = [settled(g,i,count) for i in range(8)]
    # The logical rows are indexed by the permutation. SumsExact counts
    # each lock once. VaultCovers is specialized to this portfolio and
    # these markets, including accrued fees (zero for absent accounts).
    fees = z.IntVector("fee",8)
    cap = g.add(z.And(words(capital,vault,*fees),vault<MAX,
        capital+z.Sum([r.cost for r in slots])+z.Sum(fees)<=vault))
    sizes = [g.infer("position cost",[r.costdef,r.leg,r.amounts],r.cost>=0) for r in slots]
    legs = []
    for r in slots:
        budget = g.infer("room for this market",[cap,*sizes],r.cost<MAX)
        start = len(g.guards)
        q = settle(g,r,budget)
        q.shared = g.guards[start:]
        require(len(q.shared)==5,"incomplete settlement")
        legs.append(q)

    gross = capital+z.Sum([q.credit for q in legs])
    total = z.Sum([q.due for q in legs])
    older = [sum((q.due for q in legs[:i]),Z) for i in range(9)]
    before = [sum((q.credit for q in legs[:i]),capital) for i in range(9)]
    cash = [walk.excess(gross,debt) for debt in older]
    balance = g.infer("projected vault covers both passes",[cap,*(q.partition for q in legs)],
        z.And(words(capital,vault,*(q.credit for q in legs),*(q.reserve for q in legs)),
              vault<MAX,gross+z.Sum([q.reserve for q in legs])<=vault))
    debts = g.infer("all position debts",[q.short for q in legs],words(*(q.due for q in legs)))
    # The debt and credit words here are defined by the audit arithmetic
    # on the initial records. These two premises are exactly the two
    # alternative antecedents, not the middle guard of either operation.
    broke = [q.due>cash[i] for i,q in enumerate(legs)]
    premise = g.add(z.Not(z.Or(*broke)) if tag==10 else z.Or(*broke))
    price = [g.add(z.Implies(broke[i],z.Or(r.status==1,
        z.And(r.status==0,r.mark>0,now<=r.last+r.age)))) for i,r in enumerate(slots)] if tag==12 else []
    for i,q in enumerate(legs):
        g.infer("no dummy witness",[q.absent],z.Implies(i>=count,z.Not(broke[i])))
    # The entry and cursor obligations are linked to the sparse physical
    # layout below. In particular entry sets free to the same capital.
    flags = z.IntVector("occupied",8)
    dex,rent,sol = z.Ints("dex_key portfolio_rent dex_rent")
    initial = g.add(z.And(*(fits(a,1) for a in flags),fits(dex,32),words(rent,sol),
        rent>0,sol>0,count==z.Sum([call.bit(a!=0) for a in flags])))
    locations = placed(g,slots,flags,dex,count,initial)
    entry,de = g.use("entry",[initial,balance],wire=z.IntVal(tag),dex=dex,link=dex,
        dex_sol=sol,magic=z.IntVal(1480934480),rent=rent,marker=z.IntVal(1330398800),
        length=z.IntVal(904),count=count,capital=capital,**{str(a):a for a in flags})
    free,debt = entry.free,entry.debt
    prefix = g.infer("initial carry",[balance,*de],z.And(words(free,debt),
        free==before[0],debt==least(older[0],MAX)))
    for i,q in enumerate(legs):
        room = g.infer("credit prefix",[balance,prefix],
                       z.And(words(free,debt),free+q.credit<=vault,vault<MAX))
        looked,dl = g.use("look",[room,q.carry],left=q.b.lock,mm=q.mm,
                          paid=q.p.paid,free=free,due=q.b.due,debt=debt)
        transfer = g.infer("look result",[room,q.carry,*dl],z.And(
            words(looked.free,looked.debt),looked.free==free+q.credit,
            looked.debt==least(debt+q.due,MAX)))
        # On skipped suffix entries both contributions are zero.
        g.infer("masked first visit",[transfer,q.absent,room],
            z.Implies(i>=count,z.And(looked.free==free,looked.debt==debt)))
        free,debt = looked.free,looked.debt
        prefix = g.infer("next first carry",[transfer,prefix,debts],
            z.And(words(free,debt),free==before[i+1],debt==least(older[i+1],MAX)))
    selected = g.infer("audit implies the gate input",[balance,debts,prefix,premise],
        z.And(words(free,debt),free==gross,free<MAX,
              debt<=free if tag==10 else debt>free))
    gate,dg = g.use("gate",[selected],free=free,total=debt)
    free,spare = gate.free,gate.spare
    carry = g.infer("first second-pass carry",[selected,*dg,prefix,debts],z.And(
        words(free,spare),free==cash[0],spare==0 if tag==12 else spare==gross-total))
    first_spare,gate_carry = spare,carry
    bounds,rows = [],[]
    for i,q in enumerate(legs):
        room = g.infer("unspent balance and this market",[balance,debts,carry],
                       free+q.reserve<MAX)
        f,s,handoff,bound,row = replay(g,q,tag,now,clock,free,spare,carry,room,
                                       price[i] if tag==12 else None)
        bounds.append(bound)
        rows.append(row)
        # Unlike a zero charge, a padded entry cannot increment the close
        # counter or use a unit of top-up. Carry only actual visits.
        f,df = g.let(z.If(i<count,f,free))
        s,ds = g.let(z.If(i<count,s,spare))
        carry = g.infer("next second carry",[carry,*handoff,q.absent,debts,df,ds],
            z.And(words(f,s),f==cash[i+1],s<=i+1 if tag==12 else s<=spare))
        free,spare = f,s

    columns,caps = write_columns(g,rows,bounds,locations)
    flag = z.Int("old_flag")
    flag_range = g.add(fits(flag,4))
    g.use("totals",[*caps,carry,flag_range],**columns,old_bankrupt=flag,spare=spare)
    g.known(*g.guards)
    residual = z.Sum([q.reserve for q in legs])
    handoffs = [balance,debts,prefix,selected,carry,gate_carry]
    g.infer("gate and exact remaining money",handoffs,z.And(
            words(free,gross,residual,vault,debt,first_spare),gross+residual<=vault,vault<MAX,
            debt<=gross if tag==10 else debt>gross,
            free==walk.excess(gross,debt),first_spare==free))
    spec = observations(project,"walk_total_pass",3,
        {"balances.key":Z,"tag":z.IntVal(tag),"vault":vault,"residual":residual,"debt":debt,
         "balances.gross":gross,"balances.spare":Z,"balances.remaining":Z},
        {"balances.gross":gross,"balances.spare":first_spare,"balances.remaining":free},
        None,z.And(*handoffs),"PortfolioText.OneOfThemWorks through both passes "+str(tag))
    return spec,dict(checked_steps=g.steps,scalar_definitions=len(g.defs),guards=len(g.guards),
                shared_settlements=len(legs))


def physical(rules,tag):
    # Arbitrary slot and arbitrary payload word. Resolve the offset with
    # the actual first-match fold. Then prove one store preserves every
    # sibling and the matches of every later market. Instantiating this
    # on each payload word justifies the shared settlement of that rank.
    active,ids,keys,data = (z.IntVector(k,8) for k in ("active","id","key","data"))
    rent,dex,previous,sought,target,newer = z.Ints("rent dex previous sought target newer")
    flags = [a!=0 for a in active]
    hits = [z.And(a,n==sought) for a,n in zip(flags,ids)]
    market = z.And(fits(dex,32),fits(target,32),words(rent,sought,previous,*ids,*data),
        rent>0,sought>previous,*(fits(k,32) for k in keys),*(fits(a,1) for a in active))
    inputs = dict(dex=dex,previous=previous,rent=rent,marker=z.IntVal(1347701581),
                  linked=dex,sought=sought,target=target)
    for column in (active,ids,keys):
        inputs.update({str(v):v for v in column})
    allowed,cursor = at(rules,"visit",**inputs)
    clear,new = z.Ints("clear replacement")
    for i in range(8):
        model = Builder(None)
        model.rows = [dict(active=Word(a,255),id=Word(n),key=Word(k,2**256-1),mm=Word(x))
                      for a,n,k,x in zip(active,ids,keys,data)]
        model.scope = (2,i)
        model.present = z.BoolVal(True)
        offset = Word(cursor["offset"],scope=model.scope)
        read = model.select(offset)
        match = z.And(market,hits[i],keys[i]==target,*(z.Not(hits[j]) for j in range(8) if j!=i))
        prove("Portfolio rank "+str(i),match,z.And(
            allowed,cursor["previous"]==sought,offset.value==i*96,
            read["active"].value==active[i],read["id"].value==ids[i],
            read["key"].value==keys[i],read["mm"].value==data[i]))
        # The preceding equality allows specialization to this offset.
        model.store(Word(z.IntVal(i*96),scope=model.scope),
            dict(cleared=Word(clear,1,model.scope),mm=Word(new,CAP,model.scope)))
        unchanged = []
        for j,row in enumerate(model.rows):
            if j!=i:
                unchanged.extend([row["mm"].value==data[j],row["id"].value==ids[j],
                                  row["key"].value==keys[j],row["active"].value==active[j]])
            unchanged.append(z.And(row["active"].value!=0,row["id"].value==newer)==
                             z.And(flags[j],ids[j]==newer))
        prove("Portfolio store "+str(i),z.And(ids[i]==sought,sought<newer,0<=new,new<=CAP,
               z.Or(clear==0,clear==1)),z.And(*unchanged,model.rows[i]["mm"].value==new))
    # Any unvisited physical slot was inactive and had three zeros by
    # SumsExact. Any visited slot was overwritten with the bounded row.
    # The real reduction must succeed in physical order too.
    wit.terminal(rules,tag)


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["compiler"]==CURRENT_COMPILER and build["reference"]==UPSTREAM,
            "wrong totality project")
    chain = Builder(project)
    digests,contracts,checks,cache = {},[],{},{}
    common = None
    wit.projection()
    for tag,(name,pin) in call.PINS.items():
        key = str(tag)
        row,item = inventory[key],history["selectors"][key]
        raw = (project/name).read_bytes()
        digest = sha256(raw).hexdigest()
        require(tag in build["generated"] and row["generated"] and row["output"]==name and
                digest==pin==row["source_sha256"]==build["bindings"][key]["source"]==
                item["source_sha256"] and not item["external_calls"] and not item["closed"],
                "unbound totality "+key)
        digests[key] = digest
        source = raw.decode("ascii")
        guards,tail = walk.parse(source,tag,count_closes=(tag==12))
        lines = [""]+[s.strip().replace("look_","") for s in source.splitlines()]
        start = 685 if tag==10 else 681
        require(lines[47:627]==lines[start:start+580],"different second settlement")
        if common is None:
            common = lines[47:655]
            call.lookup(chain)
            call.booking(chain,lines)
            call.margins(chain,lines)
            call.first_visit(chain,lines)
        else:
            require(lines[47:655]==common,"different settlement")
        call.entry(chain,tag)
        call.gate(chain,tag,guards)
        call.second_visit(chain,tag,lines)
        if tag==12:
            call.close_visit(chain,lines)
            wit.wide_moves(lines)
            wit.wide_limits(lines)
        call.row_effect(chain,tag,lines)
        call.reduction(chain,tag,tail)
        wit.headers(chain.rules,tag)
        physical(chain.rules,tag)
        spec,proof = passes(project,chain.rules,tag,cache)
        checks[key] = proof
        contracts.append(spec)
    return dict(targets=["PortfolioText.OneOfThemWorks"],scope=__doc__,selectors=[10,12],
        source_sha256=digests,reference=UPSTREAM,checks=checks,contracts=contracts,
        implications=len(cache),history_proved=False,formal_equivalence=False)
