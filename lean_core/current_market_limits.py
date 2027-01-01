"""Positions.Limits for open interest, raw units, price and active shares.

On a successful visit, preserve the two side bounds, active equality,
ShareKept, the notional limit and the zero-mark implication. Decode the
actual sale, takeover, price, close, clear and gains writers. Quantify
over all integer inputs satisfying the incoming clauses and relevant
Sane position bounds. Use ordinary induction over disjoint visits.
The result is local to these clauses and conditional on the arithmetic
cuts and account model in the report.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import TAGS, CURRENT_COMPILER, UPSTREAM, verify_image
from current_counts import PINS, section
from current_price_call import Invocation
from current_trading import chunk, observe
from current_walk import writes
from source_offer import PINS as TRADE_PINS, shape
from source_price import required, PRICE_LIMIT
from source_search import Indexed, contract
from source_walk import layout
from source_walk_close import Fragment


OI = 10**13
RAW = 10**16
NOTIONAL = 10**17
POS = 10**6
ZERO = z.IntVal(0)


def shared(c,u):
    return z.Or(c==0,u<=1000*c)


def side(c,u,live):
    return z.And(c<=OI,c<=u,u<=RAW,z.Implies(live,shared(c,u)))


def high(a,b):
    return z.If(a>=b,a,b)


def arithmetic():
    # Strict inequalities become weak ones only at integral boundaries.
    a,b = z.Ints("a b")
    prove("Limits integral rounding",a<b+1,a<=b)
    c,u,h,k,r,x,t,d = z.Reals("contracts raw had held removes adds taken issued")
    base = z.And(0<=c,c<=u,u<=RAW,h>=0,h<=u)
    prove("Limits held_bounds",z.And(base,u>0,k>=0,k*u<=h*c,h*c<(k+1)*u),
          z.And(k<=c,k<=h,h+c<u+k+1),"QF_NRA")
    prove("Limits exact held without a cut",z.And(base,c==u,k==h),
          z.And(k<=c,h+c<=u+k,k*u<=h*c),"QF_NRA")
    # For the full reduction, take all h units for the k contracts.
    # For any smaller quantity the handler uses a ceiling.
    prove("Limits partial reduction ceiling",z.And(
          base,c>0,0<=r,r<=c,0<=t,(t-1)*c<r*u,r*u<=t*c),
          z.And(t+c<u+r+1,t<u+1),"QF_NRA")
    prove("Limits addition floor",z.And(
          base,c>0,x>=0,d>=0,d*c<=x*u,x*u<(d+1)*c),
          x<d+1,"QF_NRA")
    # The loss of units per contract cannot be negative: updated
    # raw/oi is at most its entry value. This also covers full exits.
    c2,u2 = c-r+x,u-t+d
    prove("Limits ratio after a fill",z.And(
          base,c>0,r>=0,r<=c,x>=0,t>=0,t<=u,d>=0,r*u<=t*c,d*c<=x*u),
          u2*c<=u*c2,"QF_NRA")
    n,v = z.Reals("new_oi new_raw")
    prove("Limits ShareKept on active positive side",z.And(
          c>0,n>=0,u<=1000*c,v*c<=u*n),
          z.And(v<=1000*n,z.Implies(n==0,v<=0)),"QF_NRA")
    # Bind the two rounding branches to the hypotheses of the ratio lemma.
    prove("Limits selected conversions",z.And(
          base,c>0,k>=0,k*u<=h*c,0<=r,r<=k,0<=x,
          z.If(r==k,t==h,r*u<=t*c),z.If(z.Or(x==0,u==c),d==x,d*c<=x*u)),
          z.And(r*u<=t*c,d*c<=x*u),"QF_NRA")
    # The no-growth branch need not check notional a second time.
    price = z.Real("mark")
    prove("Limits nonincreasing larger side",z.And(
          0<=n,n<=c,0<=price,c*price<=NOTIONAL*POS),n*price<=NOTIONAL*POS,"QF_NRA")
    prove("Limits full-width counts and products",z.And(
          0<=x,x<=MAX,0<=u,u<=RAW,0<=c,c<=OI,0<=price,price<=PRICE_LIMIT),
          z.And(x*u+c<2**128,x*price+POS-1<2**128),"QF_NRA")


def scalar(code,env):
    # Error labels do not change checked evaluation on a successful visit.
    body = [re.sub(r" else (32|101|114)$"," else 34",s) for s in code]
    return Fragment(body,env)


def price(project,source):
    p = Invocation(source)
    m = p.before_word
    x = p.values["notional_num"]
    value = p.ix[1,8]
    larger = high(m(320),m(328))
    ok = z.And(*p.domain,required(p),p.links["budget"],p.gates["budget"],
               0<=x,x<=MAX*PRICE_LIMIT)
    prove("Limits updateOracle notional and price",ok,z.And(
          p.operands["notional_num"][0]==larger,p.operands["notional_num"][1]==value,
          p.after_word(280)==value,0<value,value<=PRICE_LIMIT,
          p.reg(34)==(x+POS-1)/POS,x<=NOTIONAL*POS))
    return observe(project,"market_limits_price",4,
          dict(quote=value,whole=x/POS,leftover=x%POS),dict(mark=m(280)),
          dict(mark=p.after_word(280),worth=p.reg(34)),ok,"Limits 4 new mark")


# Register positions in the three emitted inlinings. The split and
# side-change blocks have different offsets on takeover.
# split, move, long held, short held, seller long units, buyer short units, quantity
FILL = {
    11:(0,0,42,39,"step_fn1_calc5","step_fn0_calc8","leg_qty"),
    15:(166,159,208,204,194,188,163),
    23:(29,29,72,68,56,50,"quote_size"),
}


def trade_header(tag,lines):
    shift,n,hl,hs,_,_,quantity = FILL[tag]
    group = "takeover_books" if tag==15 else "trade_books"
    prefix = f"account {group} remaining group 16 market owned "
    header, = [s for s in lines if s.startswith(prefix)]
    size,fields = layout(header,prefix)
    for name,at,num,reg in (("oiLong",320,1,233),("oiShort",328,4,253),
                           ("rawBasisLong",336,2,235),("rawBasisShort",344,5,255)):
        require(size==472 and fields[name]==(at,8) and
                lines.count(f"let step_read_{num}:u64 = market.{name}")==1 and
                [s for s in lines if s.startswith("market."+name+" = ")]==
                [f"market.{name} = calc{reg+n}"],"Limits side wire "+name)
    require("let step_read_13:u64 = market.markPrice" in lines and
            fields["markPrice"]==(280,8),"fill mark")
    mark,status = z.Ints("mark status")
    if tag==15:
        now,last,age,flag = z.Ints("now last age flag")
        env = {"step_read_13":mark,"st_slot":now,"step_read_25":last,"step_read_26":age,17:flag}
        test = scalar(chunk(lines,18,23),env)
        dom = z.And(words(*env.values()),flag<=1)
    else:
        env = {"step_read_13":mark,3:status}
        test = scalar(chunk(lines,15,10),env)
        dom = words(*env.values())
    prove("Limits mark flags "+str(tag),dom,z.And(*test.flags))
    prove("Limits fill excludes mark zero "+str(tag),z.And(dom,test.ok,*test.stale),mark>0)

    # No assumption on the ratio of the two closing quantities.
    # A handoff changes neither net OI. A matched close reduces both.
    qty,long,short,live = z.Ints("order held_long held_short live")
    data = {quantity:qty,hl:long,hs:short,4:live}
    part = scalar(chunk(lines,44+shift,50)+chunk(lines,69+n,6)+
                  chunk(lines,215+n,32)+chunk(lines,237+n,24),data)
    ok = z.And(words(*data.values()),live<=1,part.ok)
    closed,opened = part[47+shift],part[53+shift]
    change = opened-closed
    prove("Limits both net OI changes "+str(tag),ok,z.And(
          part[217+n]<=long,part[238+n]<=short,
          part[220+n]-part[217+n]==change,part[240+n]-part[238+n]==change,
          (part[69+n]==1)==(opened==0),z.Implies(live==0,opened==0)))


def occurrence(lines,old,new):
    require(sum(s.count(old) for s in lines)==1,"Limits arithmetic operand "+old)
    return [s.replace(old,new) for s in lines]


def trade_side(project,tag,lines,short):
    _,delta,hl,hs,sl,bs,_ = FILL[tag]
    n = delta+20*short
    count,basis = ("step_read_"+str(i+3*short) for i in (1,2))
    held_key,had_key = (hs,bs) if short else (hl,sl)
    c,u,h,k,r,a = z.Ints("contracts raw had held removes adds")
    q,take,issue = z.Ints("floor_held ceil_retired floor_issued")
    base = z.And(words(c,u,h,k,r,a,q,take,issue),c<=u,c<=OI,u<=RAW,h<=u)
    # Execute the actual capacity branch. When U=C the quotient is h,
    # including the empty-side convention. Otherwise q=floor(h*C/U).
    prefix = []
    env = {count:c,basis:u,had_key:h,"floor_held":q}
    if tag==11:
        prefix = chunk(lines,19 if short else 23,4)
    cap = chunk(lines,held_key,10)
    operand = "calc"+str(had_key) if isinstance(had_key,int) else had_key
    cap = occurrence(cap,f"u128({operand}) * u128({count}) / u128({basis})","u128(floor_held)")
    decoded = scalar(prefix+cap,env)
    label = f"Limits {tag} "+("short" if short else "long")
    floor = z.Implies(c<u,z.And(q<=c,q<=h,h+c<=q+u))
    prove(label+" capacity",z.And(base,floor),z.And(
          decoded.ok,decoded[held_key]==z.If(u==c,h,q),decoded[held_key]<=c,
          h+c<=decoded[held_key]+u))
    # Save the exact rounded source operands. The fallback for a
    # complete close takes h even when no whole contract remains.
    body = chunk(lines,221+n,46)
    plus = f"u128(calc{220+n}) * u128({basis}) / u128({count})"
    minus = f"(u128(calc{217+n+short}) * u128({basis}) + u128({count} - 1)) / u128({count})"
    body = occurrence(occurrence(body,plus,"u128(issue)"),minus,"u128(take)")
    p = scalar(body,{count:c,basis:u,held_key:k,had_key:h,217+n+short:r,220+n:a,
                     "issue":issue,"take":take})
    # These linear consequences of exact divisions are proved in
    # arithmetic(). The cross-product rule there handles ShareKept.
    dom = z.And(base,k<=c,h+c<=k+u,r<=k,p.ok,
                z.Implies(k!=r,take+c<=u+r),
                z.Implies(z.And(a>0,c!=u),a<=issue))
    out,raw,t,d = p[233+n],p[235+n],p[231+n],p[227+n]
    prove(label+" emitted move",dom,z.And(
          t==z.If(r==k,h,take),d==z.If(z.Or(a==0,c==u),a,issue),
          t<=u,t+c<=u+r,a<=d,out==c-r+a,raw==u-t+d,out<=raw,raw<=RAW,
          z.Implies(c==0,shared(out,raw))))
    return observe(project,"market_limits_fill",4,
          dict(removes=r,adds=a,taken=t,issued=d),dict(oi=c,raw=u),
          dict(oi=out,raw=raw),dom,label+" move")


def cap(tag,lines):
    n = FILL[tag][1]
    body = chunk(lines,258+n,25)
    expression = f"u128(calc{258+n}) * u128(step_read_13)"
    body = occurrence(body,expression,"u128(value_product)")
    a,b,x,y,limit,no,w = z.Ints("old_l old_s post_l post_s configured no_growth value_product")
    env = {233+n:x,253+n:y,69+n:no,"step_read_19":limit,"value_product":w}
    p = scalar(body,env)
    base = z.And(words(a,b,x,y,limit,no),a<=OI,b<=OI,no<=1,
                 x-a==y-b,z.Implies(no==1,x<=a),w>=0,w<=MAX*PRICE_LIMIT)
    prove("Limits notional flags "+str(tag),base,z.And(*p.flags))
    prove("Limits OI and notional guard "+str(tag),z.And(base,p.ok),z.And(
          p[258+n]==high(x,y),x<=OI,y<=OI,z.Implies(a==b,x==y),
          z.Or(high(x,y)<=high(a,b),w<=NOTIONAL*POS)))



def liquidation(project,source):
    lines = [""]+[s.strip() for s in source.splitlines()]
    start,dest = writes(lines)
    args = {n:z.Int("close_"+str(n)) for n in
        (1,2,7,11,12,13,18,25,28,31,37,39,40,41,109,126,159,170,172,173,
         174,175,182,215,"spare","walk_slot")}
    which,l,s,lr,sr = z.Ints("which l s lr sr")
    choose = Fragment(lines[686:690]+lines[731:735]+lines[737:741]+lines[745:761],
                      {1:which,26:s,27:l,29:sr,30:lr})
    prove("Limits 12 side rotation",words(which,l,s,lr,sr),z.And(choose.ok,
          choose[28]==z.If(which==1,l,s),choose[37]==z.If(which==1,s,l),
          choose[31]==z.If(which==1,lr,sr),choose[39]==z.If(which==1,sr,lr)))
    active = Fragment(lines[717:721],{7:args[7]})
    args[23] = active[23]
    qty,c,u,other,rest,k = args[2],args[28],args[31],args[37],args[39],z.Int("retire")
    live = args[7]==0
    body = occurrence(lines[1466:start],"u128(calc2) * u128(calc28) / u128(calc31)","u128(held_cut)")
    p = Fragment(body,{**args,"held_cut":k})
    base = z.And(words(*args.values(),k),args[215]<=1,side(c,u,live),side(other,rest,live),
                 z.Implies(live,c==other),qty<=u,z.Implies(c<u,z.And(k<=c,qty+c<=u+k)))
    prove("Limits 12 flags",base,z.And(active.ok,(args[23]==1)==live,*p.flags))
    ok = z.And(base,p.ok,*p.stale)
    c2,u2,b2,status = (p[dest[x]] for x in ("own","raw","other","status"))
    prove("Limits 12 all paths",ok,z.And(
          c2<=c,u2<=u,b2<=other,p[dest["legs"]]<=args[41],
          side(c2,u2,status==0),side(b2,rest,status==0),
          z.Implies(status==0,z.And(live,c2==b2))))
    closed = z.And(ok,args[215]==0,p[253]==1)
    return observe(project,"market_limits_close",4,
        dict(retired=p[248],units=qty),dict(own=c,other=other,basis=u,rest=rest),
        dict(own=c2,other=b2,basis=u2,rest=rest),closed,"Limits active close")


def clear(source):
    p = Indexed(source)
    t = contract(p)
    m = lambda i:p.before["market",i,8]
    w = lambda i:p.after["market",i,8]
    live = t["status"]==0
    dom = z.And(t["domain"],p.ok,side(m(320),m(336),live),side(m(328),m(344),live),
                z.Implies(live,m(320)==m(328)),p.side<=2)
    prove("Limits 13",dom,z.And(t["operands"],t["market"],w(320)<=m(320),
          w(328)<=m(328),w(352)<=m(352),w(336)<=m(336),w(344)<=m(344),
          side(w(320),w(336),live),side(w(328),w(344),live),
          z.Implies(live,w(320)==w(328))))


def zero_mark(tag,source):
    lines = [""]+[s.strip() for s in source.splitlines()]
    entry,locked,pool,cash,lent,cap,kept,free,status,index = z.Ints(
        "entry locked pool cash lent cap kept free status index")
    prefix = Fragment(section(lines,23,24)+lines[
        lines.index("var calc24:u64 = 0"):lines.index("let calc26:u64 = market.short_oi")],
        {1:ZERO,3:entry,7:status,10:index})
    prove("Limits flat entry "+str(tag),words(entry,status,index),
          z.And(prefix.ok,prefix[25]==entry))
    inputs = {2:ZERO,3:entry,4:ZERO,5:locked,25:entry,32:pool,33:cash,
              34:ZERO,35:lent,23:prefix[23],134:cap,128:kept,"free":free}
    p = Fragment(section(lines,42,89)+section(lines,135,176),inputs)
    require(not p.flags and not p.stale and lines.count("market.gains = calc155")==1 and
            "let calc34:u64 = market.gains" in lines,"zero mark visit")
    prove("Limits no gains "+str(tag),z.And(words(*inputs.values()),p.ok),
          z.And(p[155]==0,p[175]==0))


def initialize(source):
    from source_market import CheckedSource, specification
    p = CheckedSource(source)
    allowed,state,frame,_,square,product = specification(p)
    require(frame,"market creation frame")
    x,y = z.Ints("square product")
    def cut(t):
        return z.substitute(t,(product,y),(square,x))
    accepted = z.And(*p.domain,cut(p.ok),
                     z.Implies(z.And(p.ix[33,8]<=1500,p.ix[17,8]<=10000),
                               z.And(0<=x,x<=27000000,0<=y,y<=102000000)))
    prove("Limits 2 initial rules and zero mark",accepted,z.And(
          cut(allowed),cut(state),*(p.after["market",i,8]==0
          for i in (280,320,328,336,344,352,376))))


def claim(source):
    from source_claim import Claim,M,linear,promises
    p = Claim(source)
    _,_,product,ratio = promises(p)
    wide,q = z.Ints("claim_wide claim_quotient")
    def cut(expr):
        return linear(z.simplify(z.substitute(expr,(ratio,q),(product,wide))))
    prove("Limits claim 17",z.And(*p.domain,0<=wide,wide<=MAX**2,0<=q,q<=MAX**2,cut(p.ok)),
          cut(p.after[M,376,8])<=p.before[M,376,8])


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    frame = history["selectors"]
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER and
            set(frame)==set(map(str,TAGS)),"market limits build")
    sources,hashes = {},{}
    for tag in TAGS:
        k = str(tag)
        item = rows[k]
        raw = (project/item["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(item["generated"] and digest==item["source_sha256"]==
                frame[k]["source_sha256"]==build["bindings"][k]["source"],"Limits source "+k)
        sources[tag] = raw.decode("ascii")
        hashes[k] = digest
        if tag in TRADE_PINS:
            require(digest==TRADE_PINS[tag][1],"changed trade "+k)
            shape(tag,sources[tag])
        elif tag in PINS:
            require(digest==PINS[tag],"changed market writer "+k)
    def writers(a,b):
        return sorted(int(k) for k,row in frame.items()
                      if any(lo<b and hi>a for _,lo,hi in row["market_write_ranges"]))
    for a,b,tags in ((280,288,[2,4]),(320,352,[2,11,12,13,15,23]),
                     (352,360,[2,11,12,13,15,23]),(376,384,[2,10,11,12,15,17,23]),
                     (4,5,[2,12,14,16]),(6,280,[2]),(464,472,[2])):
        require(writers(a,b)==tags,("Limits frame",a,b,writers(a,b)))
    for tag,status in ((14,1),(16,2)):
        if tag==14:
            from source_market import CheckedSource
            wind = CheckedSource(sources[tag])
            prove("Limits wind down",z.And(*wind.domain,wind.ok),wind.after["market",4,1]==status)
        else:
            require(f"market.status = {status}" in sources[tag],"status transition")
    # Apply the incoming heldIn inequalities to the singleton portfolio.
    # Even allowing an otherwise empty flat row, there can be no units
    # or unpaid gains at mark zero.
    direction,units,gain,legs,total,mark = z.Ints("direction units gain legs total mark")
    prove("Limits zero-mark singleton",z.And(words(direction,units,gain,legs,total,mark),
          z.Implies(mark==0,z.And(legs==0,total==0)),gain<=total,
          z.If(direction==0,0,1)<=legs,z.Implies(direction==0,units==0)),
          z.Implies(mark==0,z.And(direction==0,units==0,gain==0)))
    arithmetic()
    initialize(sources[2])
    contracts = [price(project,sources[4]),liquidation(project,sources[12])]
    clear(sources[13])
    claim(sources[17])
    for tag in (10,12):
        zero_mark(tag,sources[tag])
    for tag in FILL:
        lines = [s.strip().replace("step_fn2_calc","calc") for s in sources[tag].splitlines()]
        trade_header(tag,lines)
        cap(tag,lines)
        for short in (0,1):
            contracts.append(trade_side(project,tag,lines,short))
    return dict(targets=["Headline.KeepsSane","Headline.StaysSane"],scope=__doc__,
        contracts=contracts,source_sha256=hashes,formal_equivalence=False,
        assumptions=["Incoming Limits, Sane row shapes and singleton heldIn inequalities for "
                     "the selected market, including its units, active legs and gains.",
                     "Successful checked visits, canonical active flag, exact wide product, floor "
                     "and ceiling operations at the displayed source cuts.",
                     "Decoded source and IR semantics, disjoint accounts, ordered visits, callbacks "
                     "preserving the market and row model."],
        excludes=["Funding premium and owed, Lending and resolved loans, full Sane and history induction"])
