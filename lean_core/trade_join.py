"""Trace instantiation of the paired economic induction for OfferCall 11 and 23.

The inputs to this composition are the decoded booking, cost, fee, margin,
credit, scan and distinct-slot results of the companion checks.  No prefix
is assumed affordable.  Run with current_trade_admission, current_trade_scan,
current_offer_state and current_offer_traversal on the very same execution.
"""
from hashlib import sha256

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_offer_state import Edges, LABELS, roles, same
from current_trade_admission import CAP, Cut, NAMES, ONE, ZERO, ledger, operands, totals
from current_trade_path import COLUMNS, bit, invariant, packed, prefix, prior, side
from source_offer import PINS

Z = z.IntVal
TOP = Z(MAX)
EMPTY = dict.fromkeys(COLUMNS,ZERO)
SCAN = ("st_counts","st_credT","st_credM")


def minus(a,b):
    return z.If(a>=b,a-b,TOP-(b-a)+ONE)


def plus(a,b):
    return z.If(a<=TOP-b,a+b,a-(TOP-b)-ONE)


def smaller(a,b):
    return z.If(a<=b,a,b)


def instantiate(term,env,actual):
    return z.substitute(term,*((v,actual[k]) for k,v in env.items()))


def schema(tag):
    # Economic leaves are at the output of the booking, payment, fee,
    # conversion and margin lemmas.  Here and credit are physical order.
    # Loss, realization, fees and new margins are buyer/seller order.
    columns = ("here","loss","realized","mm","im","fee","adds","credit")
    names = ["pool","cross","reward","diff","up","band"]
    names += [k+s for k in columns for s in "TM"]
    if tag==23:
        names.append("direction")
    x = {k:z.Int("join_"+k) for k in names}
    direct = tag==11
    normal = z.BoolVal(True) if direct else bit(x["direction"]!=ZERO)==ONE

    def orient(a,b):
        return a if direct else z.If(normal,a,b)

    amt = z.If(x["up"]==ONE,x["diff"],ZERO)
    rest = minus(x["diff"],amt)
    pool = x["pool"]+x["cross"]
    exposure = x["diff"]+x["feeT"]+x["feeM"]
    pre = [words(*x.values()),x["band"]<=1,x["up"]<=1,
           exposure+x["reward"]<=MAX,
           x["creditT"]+x["creditM"]+x["realizedT"]+x["realizedM"]
           <=pool+x["lossT"]+x["lossM"]]
    value = {}
    checks = []
    for i,s in enumerate("TM"):
        h = orient(x["here"+s],x["here"+"MT"[i]])
        a,b = x["loss"+s],x["realized"+s]
        mm,im = x["mm"+s],x["im"+s]
        fee,adds = x["fee"+s],x["adds"+s]
        used = smaller(a,h)
        debt = minus(a,used)
        cash = minus(h,used)+b
        kept = smaller(smaller(h,cash),mm)
        paid,got = (amt if i==0 else rest)+fee,(rest if i==0 else amt)
        code = bit(adds!=ZERO)+bit(x["band"]+bit(paid<=got)<=ZERO)
        pre += [mm<=CAP,im<=CAP,z.Implies(adds==0,fee==0)]
        checks += [debt==z.If(a>h,a-h,0),
                   bit(code>ZERO)==bit(z.Or(adds>0,z.And(x["band"]==0,paid>got))),
                   paid-got==fee+z.If(x["up"]==1-i,x["diff"],-x["diff"])]
        value[s] = dict(loss=a,debt=debt,realized=b,kept=kept,release=minus(cash,kept),
                        paid=paid,got=got,mm=mm,im=im,code=code)

    row = dict(count=ONE,pots=pool,reward=x["reward"],exposure=exposure)
    flags = []
    for i,s in enumerate("TM"):
        a,b = value[s],value["MT"[i]]
        for k in a:
            if k!="code":
                row[k+s] = orient(a[k],b[k])
        code = a["code"]
        if tag==23:
            code = (bit(x["direction"]!=ZERO)*bit(code>ZERO)
                    +bit(x["direction"]==ZERO)*bit(b["code"]>ZERO))
        flags.append(code)
        checks.append(bit(code>ZERO)==orient(bit(a["code"]>ZERO),bit(b["code"]>ZERO)))
        row["needs"+s] = bit(code>ZERO)
        row["here"+s],row["credit"+s] = x["here"+s],x["credit"+s]
        # Project the one-sided inequalities before summing.  The old
        # Affords bounds are weakened only in the admissible direction.
        for k in ("im","mm"):
            row["upper_"+k+s] = row[k+s]
        row["estimate"+s] = row["realized"+s]+row["credit"+s]

    changes = {"st_"+k+s:row[col+s] for s in "TM"
               for k,col in zip("dfgp",NAMES,strict=True)}
    for s in "TM":
        changes["st_cred"+s] = row["credit"+s]
    changes["st_counts"] = plus(bit(flags[0]>ZERO),z.If(flags[1]>ZERO,Z(65536),ZERO))
    checks.append(changes["st_counts"]==row["needsT"]+65536*row["needsM"])
    require(set(row)==set(COLUMNS),"incomplete paired row")
    # Split on the actual two branches so the selector products have
    # constant coefficients.  This uses no premise on which party buys.
    for flip in range(1+int(tag==23)):
        if direct:
            goal = z.And(*checks,invariant(row))
        else:
            # The wire's direction is converted by calc47 to a bit.
            goal = z.substitute(z.And(*checks,invariant(row)),
                                (x["direction"],Z(1-flip)))
        prove("Offer join local booking "+str((tag,flip)),z.And(*pre),
              z.simplify(goal),timeout_ms=30000)
    return x,row,changes


def physical(e,i,model):
    """Instantiate the same expression DAG at one physical fill."""
    x,row,changes = model
    pos = (i,)
    tag = e.tag
    skip = 29*int(tag==23)
    gate = z.And(i<e.trace.length,e.one("let","arg0",pos).value!=ZERO)
    same(gate,e.one("let","step_tail_0",pos).path,"trade row enabled")
    def read(n):
        return e.one("let","step_read_"+str(n),pos).value
    def calc(n):
        return e.one("let","step_fn2_calc"+str(n+skip),pos).value
    def branch(n):
        return e.get("set","step_fn2_calc"+str(n+skip),pos)[0]
    def take(n,term):
        e.local(pos,n+skip,term,gate)
        return term
    def condition(n):
        p = branch(n).path
        require(z.is_and(p),"missing conditional arm")
        same(p.arg(0),gate,"economic arm parent")
        left,right = p.arg(1).children()
        return right if z.is_int_value(left) else left
    def step(key):
        return e.get("set",key,pos)[-1]

    a = dict(pool=read(6),cross=read(7),reward=read(11),diff=calc(294),
             up=take(58,condition(295)),band=take(65,calc(501).arg(0)))
    if tag==23:
        direction = take(47-skip,condition(48-skip))
        # Bind the bit used for both multipliers to the very same
        # direction comparison, including the otherwise unused zero arm.
        source = condition(47-skip)
        take(18-skip,source)
        same(direction,bit(source==ONE),"matcher orientation bit")
        a["direction"] = direction
    for j,s in enumerate("TM"):
        role = roles(tag)[j]
        stores = e.writes[role][12*i+9:12*i+12]
        a["here"+s] = read(31+7*j)
        a["loss"+s] = take(110+52*j,branch(112+52*j).value)
        a["realized"+s] = take(209+j,calc(211+j).arg(1))
        a["adds"+s] = take(220+20*j,condition(499+7*j))
        a["fee"+s] = calc(302+6*j)
        a["credit"+s] = step("st_cred"+s).value.arg(1)
        e.local(pos,535+60*int(tag==23)+8*j,a["credit"+s],gate)
        for k,n,store in zip(("mm","im"),(443,453),stores[:2],strict=True):
            expr = store.value if tag==11 else store.value.arg(1)
            a[k+s] = take(n+40*j,expr)
    current = {k:instantiate(v,x,a) for k,v in row.items()}
    for j,s in enumerate("TM"):
        role = roles(tag)[j]
        for col,offset in zip(("mm","im","kept"),(9,10,11),strict=True):
            store = e.writes[role][12*i+offset]
            same(store.path,gate,"same row replacement "+col+s)
            same(store.value,current[col+s],"physical replacement "+col+s)
    for key,v in changes.items():
        event = step(key)
        same(event.path,gate,"same enabled economic row "+key)
        same(event.value,event.before+instantiate(v,x,a),"economic increment "+key)
    return gate,current


def scan_laws():
    # Unvisited markets and traded rows contribute no other credit.
    g,h,f,x,y,p,n,m = z.Ints("scan_g scan_h scan_f x y p n m")
    take = z.Bool("untraded")
    pot = z.If(take,p,0)
    after = [z.If(take,old+credit,old) for old,credit in ((g,x),(h,y))]
    prove("Offer join two credits in a single envelope",z.And(
        words(g,h,f),g+h<=f,words(p),f+pot<=MAX,
        z.Implies(take,z.And(words(x,y),x+y<=p))),
        z.And(words(*after),sum(after)<=f+pot,
              after[0]==g+z.If(take,x,0),after[1]==h+z.If(take,y,0)))
    def put(a,w,flag):
        return z.If((a/w)%2==ZERO,a+(flag*w)%(MAX+1),a)
    # Flags come from scan_flags on the same market and positions.
    counts = packed(0,0,n,m)
    mid = put(counts,2**32,x)
    result = put(mid,2**33,y)
    prove("Offer join two stale digits",z.And(words(n,m,x,y),n<=1,m<=1,x<=1,y<=1),
        z.And(words(mid,result),result==packed(0,0,bit(n+x>0),bit(m+y>0))))


def scan(e):
    """Follow both passes from their declarations through the cut."""
    saved = {key:ZERO for key in SCAN}
    n = 48*int(e.tag==23)
    for i in range(16):
        pos = (i,)
        gate = i<e.trace.length
        qty = e.one("let","arg0",pos).value
        def calc(k):
            return e.one("let","fn2_calc"+str(k),pos).value

        # The exact joint packed word feeds the first enabled fill.
        a = saved["st_counts"]
        for j in (0,1):
            w = Z(2**(32+j))
            flags = calc(37+n+11*j)
            e.local(pos,12+n,flags.arg(0),gate,"fn2_calc")
            e.local(pos,24+n+12*j,flags.arg(1),gate,"fn2_calc")
            inc = calc(42+n+11*j)
            same(inc,(flags*w)%Z(MAX+1),"stale increment")
            a = z.If((a/w)%Z(2)==ZERO,a+inc,a)
        for j,key in enumerate(SCAN):
            event = e.get("set",key,pos)[0]
            same(event.path,gate,"scan row gate")
            same(event.before,saved[key],"first pass incoming")
            if j==0:
                same(event.value,a,"both stale digits")
            else:
                add = calc(191+j)
                same(add.arg(0),saved[key],"other credit pre-state")
                e.local(pos,183+8*(j-1),add.arg(1),z.And(gate,qty==ZERO),"fn2_calc")
                same(event.value,z.If(qty==ZERO,add,saved[key]),"credit only on zero order")
            successor = (e.get("set",key,(i+1,))[0].before if i<15
                         else e.get("set",key,(0,))[-1].before)
            e.merged(saved[key],[(gate,event.value)],successor,"scan successor")
            saved[key] = successor
    return saved


def projection(reduce):
    # Move to resident columns using the exact conclusions established
    # by margin_cut, payments and credit.  Do this once per whole book
    # to preserve the sign of net costs across different markets.
    full = prefix("join_book")
    before,_ = ledger(full,reduce)
    resident = dict(full)
    for s in "TM":
        resident["estimate"+s] = full["realized"+s]+full["credit"+s]
        for k in ("mm","im"):
            resident["upper_"+k+s] = full[k+s]
    after,old = ledger(resident,reduce)
    prove("Offer join weaken Affords "+str(reduce),z.And(invariant(full),before),
          z.And(after,invariant(resident),
                *(v==operands(resident,old)[k] for k,v in operands(full,old).items())))


def selected(condition,item):
    return {k:z.If(condition,v,ZERO) for k,v in item.items()}


def induction(reduce):
    # A simultaneous prefix/suffix split.  All future liabilities stay
    # in the one ledger, including a later profitable offsetting fill.
    gate = z.Bool("join_candidate")
    head,item,tail = (prefix("join_"+k) for k in ("head","item","tail"))
    part = selected(gate,item)
    now = totals(head,part)
    records,old = ledger(totals(now,tail),reduce)
    before,after = operands(head,old),operands(now,old)
    inc = operands(item,dict.fromkeys(old,ZERO))
    domain = z.And(invariant(head),invariant(tail),
                   z.Implies(gate,z.And(invariant(item),item["count"]==1)),records)
    claim = [invariant(part),invariant(now),words(*before.values(),*after.values())]
    for k,v in before.items():
        claim += [z.Implies(gate,v<=TOP-inc[k]),z.If(gate,v+inc[k],v)==after[k]]
    prove("Offer join skip or append "+str(reduce),domain,z.And(*claim),timeout_ms=60000)

    # Express the checked scalar moves in precisely the order used in
    # finishcalc1..8.  The guard proof itself is current_trade_admission.finish.
    book = prefix("join_complete")
    reg = operands(book,old)
    for s in "TM":
        f = side(book,s)
        cash = old["free"+s]-reg["st_d"+s]+reg["st_f"+s]+reg["st_g"+s]-reg["st_p"+s]
        prove("Offer join paid cash identity "+s,invariant(book),
              cash+f["kept"]+f["loss"]+f["paid"]==
              old["free"+s]+f["here"]+f["realized"]+f["got"])


def walk(e,model):
    # Simultaneous substitutions in the row lemma are checked in
    # physical().  At each induction edge use the same enabled branch
    # and the exact predecessor AST for every one of the eleven words.
    regs = operands(EMPTY,prior())
    for key in regs:
        same(e.one("var",key).value,ZERO,"empty paired prefix")
    opening = scan(e)
    previous = {k:opening.get(k,ZERO) for k in regs}
    active = []
    for i in range(16):
        gate,current = physical(e,i,model)
        active.append(selected(gate,current))
        for k,v in previous.items():
            event = e.get("set",k,(i,))[-1]
            same(event.before,v,"joint prefix pre-state "+k)
            successor = (e.get("set",k,(i+1,))[-1].before if i<15 else e.trace.env[k])
            e.merged(v,[(gate,event.value)],successor,"joint prefix "+k)
            previous[k] = successor

    # Instantiate the two endpoint maps used to abstract the real cash
    # guards.  Slice at the actual final register AST, never at a second
    # independently chosen tuple of totals.
    full = EMPTY
    for item in active:
        full = totals(full,item)
    old = prior()
    old["other_pots"] = ZERO
    for i in range(16):
        qty = e.one("let","arg0",(i,)).value
        pool = e.one("let","read_9",(i,)).value+e.one("let","read_10",(i,)).value
        old["other_pots"] += z.If(z.And(i<e.trace.length,qty==ZERO),pool,ZERO)
    payment = []
    for j,s in enumerate("TM"):
        role = roles(e.tag)[j]
        old["free"+s] = e.trace.initial[role+".cash"]
        old["other"+s] = e.trace.initial[role+".locked"]-full["here"+s]
        for n,k in enumerate(("mm","im")):
            touched = ZERO
            for i,item in enumerate(active):
                amount = e.one("let","step_read_"+str(29+7*j+n),(i,)).value
                touched += z.If(item["count"].arg(0),amount,ZERO)
            old["other_"+k+s] = e.trace.initial[role+"."+k]-touched
        old["other_credit"+s] = opening["st_cred"+s]
        old["stale"+s] = (opening["st_counts"]/2**(32+j))%2
    mapped = operands(full,old)
    for j,s in enumerate("TM"):
        observed = expected = old["free"+s]
        for n,k in enumerate("dfgp"):
            key = "st_"+k+s
            observed = observed-previous[key] if k in "dp" else observed+previous[key]
            expected = expected-mapped[key] if k in "dp" else expected+mapped[key]
            same(e.one("let","finishcalc"+str(1+n+4*j)).value,observed,"cash prefix "+key)
        payment.append(expected)
        same(e.one("var","finishstate"+str(1+5*j)).value,observed,"cash rescan input")
        same(e.trace.env["finishstate"+str(10+j)],previous["st_cred"+s],"carried credit")
    same(e.trace.env["finishstate4"],previous["st_counts"],"carried flags")
    return full,old,payment


def replenish(cash,held,target,raw,gain):
    delta = smaller(minus(target,held),cash)
    locked = plus(held,delta)
    clear = bit(locked==ZERO)*bit(raw==ZERO)*bit(gain==ZERO)==ONE
    return minus(cash,delta),locked,clear


def topups(e):
    cash,gap,held,target,im,raw,gain = z.Ints("join_cash gap held target im raw gain")
    sent = least(cash,gap)
    final,locked,clear = replenish(cash-sent,held,target,raw,gain)
    paid = least(cash,gap+target-held)
    prove("Offer join cash and a physical slot in touched order",z.And(
           words(cash,gap,held,target,im,raw,gain),held<=target,
           z.Implies(raw==0,z.And(target==0,im==0))),
           z.And(final==cash-paid,locked==held+paid-sent,
                 words(final,locked),locked<=target,
                 z.Implies(clear,z.And(locked==0,target==0,im==0))))
    for j,role in enumerate(roles(e.tag)):
        key = "finishstate"+str(1+5*j)
        previous = e.one("var",key).value
        for i in range(8):
            pos = (i,)
            item = e.one("set",key,pos)
            same(item.before,previous,"incoming cash on touch")
            digit = e.one("let",f"finish{j}index1",pos).value
            same(item.path,digit!=ZERO,"only a present digit consumes cash")
            args = [e.one("let",f"finishcalc{9+16*j+k}",pos).value for k in range(4)]
            new,lock,clear = replenish(previous,*args)
            store = e.writes[role][192+13*i]
            same(store.value,lock,"top up this row")
            same(store.path,item.path,"top up and debit together")
            same(item.value,new,"pay from remaining cash")
            same(e.writes[role][193+13*i].path,z.And(item.path,clear),"clear after top up")
            successor = (e.one("set",key,(i+1,)).before if i<7 else e.trace.env[key])
            e.merged(previous,[(item.path,new)],successor,"top up successor")
            previous = successor


def discharge(e,lines,full,base,payment,reduce):
    # Check the commuting substitution for every final test.  One side
    # cuts the native test directly at the economic incidence map.  The
    # other instantiates the proved universal rule at the actual sums.
    row = prefix("join_discharge")
    records,old = ledger(row,reduce)
    abstract,concrete = Cut(),Cut()
    reg,physical_reg = operands(row,old),operands(full,base)
    def plug(node,value,actual):
        abstract.bind(node,value)
        concrete.bind(node,actual)

    plug(e.trace.env["finishstate4"],reg["st_counts"],physical_reg["st_counts"])
    for j,s in enumerate("TM"):
        role = roles(e.tag)[j]
        cash = old["free"+s]-reg["st_d"+s]+reg["st_f"+s]+reg["st_g"+s]-reg["st_p"+s]
        extra = least(cash,row["mm"+s]-row["kept"+s])
        more = least(payment[j],full["mm"+s]-full["kept"+s])
        end = (cash-extra,old["other"+s]+row["kept"+s]+extra,
               old["other_mm"+s]+row["mm"+s],old["other_im"+s]+row["im"+s])
        seen = (payment[j]-more,base["other"+s]+full["kept"+s]+more,
                base["other_mm"+s]+full["mm"+s],base["other_im"+s]+full["im"+s])
        for field,v,a in zip(("cash","locked","mm","im"),end,seen,strict=True):
            plug(e.trace.env[role+"."+field],v,a)
        for col,reg_id in (("g",2+5*j),("p",3+5*j),("cred",10+j)):
            key = "st_"+col+s
            term = e.trace.env["finishstate"+str(reg_id)]
            same(term,e.trace.env[key],"unchanged finish operand "+key)
            plug(term,reg[key],physical_reg[key])
    at = lines.index("let finishcalc41:u64 = finishstate4 % 65536")+1
    tests = [g.value for (line,pos),g in e.guards.items() if line>=at and not pos]
    require(len(tests)==8,"missing closing trade guard")
    # Include the four ordered cash checks on each side before the
    # physical top-ups. Bind every operand from this very same ledger.
    first = lines.index("require input_capT >= st_dT else 107")+1
    cash_tests = [e.guards[k,()].value for k in range(first,first+16,2)]
    # Cash guards have a smaller cut. The last eight use post-scan
    # totals, so an alias at a shared carry cannot shadow those totals.
    left,right = Cut(),Cut()
    for j,s in enumerate("TM"):
        entry = e.trace.initial[roles(e.tag)[j]+".cash"]
        left.bind(entry,old["free"+s])
        right.bind(entry,base["free"+s])
        for col in "dfgp":
            key = "st_"+col+s
            left.bind(e.trace.env[key],reg[key])
            right.bind(e.trace.env[key],physical_reg[key])
    claim = z.And(*(left.read(t) for t in cash_tests),*(abstract.read(t) for t in tests))
    direct = z.And(*(right.read(t) for t in cash_tests),*(concrete.read(t) for t in tests))
    require(left.used==set(left.values) and right.used==set(right.values),"unused cash endpoint")
    require(abstract.used==set(abstract.values) and concrete.used==set(concrete.values),
            "unused economic endpoint")
    same(direct,instantiate(claim,row|old,full|base),"instantiated admission conclusion")
    prove("Offer join all native closing guards "+str((e.tag,reduce)),
          z.And(invariant(row),records),claim,timeout_ms=60000)
    from current_trade_forecast import economic_proof
    return economic_proof(e.tag,reduce,row,old,full,base,claim,direct)


def verify(tag,t,source):
    require(tag in (11,23) and t.group_size==16 and
            sha256(source.encode()).hexdigest()==PINS[tag][1],"paired source binding")
    lines = [s.strip() for s in source.splitlines()]
    e = Edges(tag,t)
    scan_laws()
    from trade_full import bind
    model = schema(tag)
    full,base,payment = walk(e,model)
    forecast = bind(e,full,base,model)
    from current_trade_forecast import scalar_proofs
    scalar_proofs()
    topups(e)
    checks = []
    for reduce in ((False,True) if tag==11 else (False,)):
        projection(reduce)
        induction(reduce)
        checks.append(discharge(e,lines,forecast,base,payment,reduce))
    return dict(targets=list(LABELS[tag]),scope=__doc__,joins=e.cut_count,
                forecast=checks,formal_equivalence=False)
