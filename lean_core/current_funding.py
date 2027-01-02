"""Selector 4, source cuts for Cranks.Price.Effect and DownAndUpCancel.

The checked source model supplies the decoded call and word semantics. The
cuts below consume arbitrary results of earlier blocks, subject to their
stated bounds. Quotients and remainders use Euclidean division, with the
actual operand expressions required at each wide cut. This does not prove
reachability, all of Price.Works, or equivalence of the executable.
"""
import ast
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from rootbit_observations import observations
from source_price import CENTER, UNIT, WINDOW, Price, required

MOD = MAX + 1
TOP = 1500 * 100000000
LIMIT = TOP * WINDOW


class Cut(Price):
    """Interpret a contiguous basic region with fresh incoming register values.

    Keep the original account declarations, signed prefix, log and the observed
    output stores. Other fields are framed only in this local interpretation.
    """
    def __init__(self, source, start, stop, incoming, products, outputs=()):
        lines = [s.strip() for s in source.splitlines() if s.strip()]
        first = lines.index("require reg4 != 0 else 103")+1
        start = lines.index(start)
        stop = lines.index(stop)
        stores = lines.index("market.long_k = reg173")
        require(first <= start < stop <= stores, "bad cut")
        self.incoming = {"reg"+str(k):v for k,v in incoming.items()}
        self.products = products.copy()
        self.inputs_at_cut = {}
        suffix = []
        seen = set()
        for line in lines[stores:-2]:
            lhs, rhs = line.split(" = ")
            if lhs in outputs:
                seen.add(lhs)
                suffix.append(line)
            else:
                suffix.append(lhs+" = "+lhs)
        require(seen == set(outputs), "missing cut output")
        super().__init__("\n".join(lines[:first]+lines[start:stop]+suffix+lines[-2:]))
        require(not self.products, "unmatched wide arithmetic")

    def typed(self, node):
        if isinstance(node,ast.Name) and node.id in self.incoming:
            require(node.id not in self.env, "shadowed cut input")
            return self.incoming[node.id], 8
        return super().typed(node)

    def expr(self, text):
        if text in self.products:
            self.inputs_at_cut[text] = self.env.copy()
            return self.products.pop(text)
        return super().expr(text)

    def reg(self, n):
        name = "reg"+str(n)
        return self.incoming[name] if name in self.incoming else self.env[name]

    def domain_of_cut(self, *facts):
        return z.And(*self.domain, self.prefix, words(*self.incoming.values()), *facts)


def division():
    # Integer division of contracts*step by units supplies q and m.
    # Polynomial implications are valid over the reals as well.
    c,s,u,q,m = z.Reals("contracts step units quotient fraction")
    dom = z.And(c>=0,c<=u,u>=1,s>=0,q>=0,m>=0,m<u,c*s==q*u+m)
    prove("Price bounded side quotient",dom,z.And(q<=s,z.Implies(q==s,m==0)), "QF_NRA")
    # In the port the low words, rather than the full products, are
    # subtracted. q*u = c*s-m, so the two low words suffice.
    lo,r = z.Ints("low fraction_word")
    prove("Price low words recover the division remainder",words(lo,r),
          (lo+MOD-(lo-r)%MOD)%MOD == r)
    k,credit,carry = z.Reals("index credit signed_carry")
    for sign in (1,-1):
        exact = k*u+credit+sign*c*s
        updated = (k+sign*q+carry)*u + (credit+sign*m-carry*u)
        prove("Price exact numerator "+str(sign),dom,exact==updated,"QF_NRA")


def move(k,r,units,q,m,win):
    credit = least(r,units-1)
    carry = z.If(win, m>=units-credit, m>credit)
    amount = q+z.If(carry,1,0)
    index = z.If(win,k+amount,k-amount)
    residue = z.If(win,credit+m-z.If(carry,units,0),credit-m+z.If(carry,units,0))
    return index,residue


def cancellation():
    # For equal and opposite nonzero gains each side has the same q,m,
    # since its units and oi are unchanged and oi <= raw. The empty-side
    # convention uses one contract and one unit in both calls.
    k,r,u,q,m = z.Ints("k r u q m")
    win = z.Bool("win")
    dom = z.And(words(k,r,u,q,m),m<u)
    a,b = move(k,r,u,q,m,win)
    c,d = move(a,b,u,q,m,z.Not(win))
    prove("Price DownAndUpCancel any unchanged side",z.And(dom,words(a,b),words(c,d)),
          z.And(c==k,d==least(r,u-1)))
    zero = z.IntVal(0)
    x,y = move(k,r,u,zero,zero,win)
    prove("Price zero gain independent of tie direction",dom,z.And(x==k,y==least(r,u-1)))


def side(project, source, short):
    name,offset = ("short",37) if short else ("long",0)
    suffix = 8 if short else 0
    label = "Price "+name
    wins,step,q,m,low = z.Ints("wins step q m low")
    parts,contracts,quotient = 139+offset,144+offset,146+offset
    wide = f"u128(reg{contracts}) * u128(reg132)"
    p = Cut(source, "var reg174:u64 = 0" if short else "var reg138:u64 = 0",
            "market.long_k = reg173" if short else "var reg174:u64 = 0",
            {127:wins,132:step},
            {wide+f" / u128(reg{parts})":q,
             f"u64(({wide}) % {MOD})":low,
             f"u64((u128(reg{quotient}) * u128(reg{parts})) % {MOD})":(low-m)%MOD},
            ("market."+name+"_k","market.rem_"+name))
    raw,oi = (p.before_word(n+suffix) for n in (336,320))
    k,r = (p.before_word(n+suffix) for n in (304,424))
    units = z.If(raw==0,1,raw)
    win = wins==int(not short)
    c = z.If(raw==0,1,oi)
    base = p.domain_of_cut(oi<=raw,wins<=1)
    prove(label+" numerator operands",base,z.And(p.reg(parts)==units,p.reg(contracts)==c,
          (p.reg(174 if short else 127)==1)==win))
    # The division cut over-approximates every possible quotient/remainder
    # pair, including zero contracts and arbitrary initial residues.
    domain = z.And(base,words(low,q,m),m<units,q<=step,z.Implies(q==step,m==0))
    expected,left = move(k,r,units,q,m,win)
    accepted = z.And(domain,p.ok)
    prove(label+" index admission",domain,p.ok==words(expected))
    prove(label+" exact step and remainder",accepted,z.And(
        p.after_word(304+suffix)==expected,p.after_word(424+suffix)==left,left>=0,left<units))
    return observations(project,"index_carry",1,
        {"parts":units,"quotient":q,"fraction":m,"wins":z.If(win,1,0),
         "balances.key":p.meta["market"]["key"],"balances.index_value":k,"balances.residue":r},
        {"balances.index_value":p.after_word(304+suffix),"balances.residue":p.after_word(424+suffix)},
        None,accepted,label+" carry")


def budget(source):
    cap, exposure = z.Ints("budget exposure")
    product = "u128(market.mark) * u128(reg21) / 10000"
    notional = "(u128(reg33) * u128(value) + 999999) / 1000000"
    p = Cut(source,"var reg5:u64 = 0","let reg37:u64 = market.config / 4294967296",
            {},{product:cap,notional:exposure})
    mark,last,change = (p.before_word(n) for n in (280,288,240))
    value = p.ix[1,8]
    diff = z.If(value>=mark,value-mark,mark-value)
    step = z.If(z.And(p.clock-last==1,change>1),change/2,change)
    oi = z.If(p.before_word(320)>p.before_word(328),p.before_word(320),p.before_word(328))
    empty = z.And(*(p.before_word(n)==0 for n in (320,328,336,344)))
    base = p.domain_of_cut(mark<=10**12,change<=1500)
    prove("Price budget operands",base,z.And(
        (p.reg(5)==1)==(value>=mark),p.reg(6)==diff,(p.reg(15)==1)==empty,
        p.inputs_at_cut[notional]["reg33"]==oi,
        z.Implies(z.Not(empty),p.inputs_at_cut[product]["reg21"]==step)))
    # mark <= 10^12, step <= 1500 imply cap <= 150,000,000,000.
    domain = z.And(base,cap>=0,cap<=150000000000,exposure>=0)
    allowed = z.And(z.Or(empty,diff<=cap),exposure<=10**17)
    prove("Price budget and notional gates",domain,p.ok==allowed)
    prove("Price budget leaves the exact funding room",z.And(domain,allowed),z.And(
        p.reg(16)==z.If(empty,0,(cap-diff)*10000),p.reg(31)==diff*10000,
        p.reg(16)+p.reg(31)<=10**16))


def timing(source):
    p = Cut(source,"var reg46:u64 = 0","var reg68:u64 = 0",{}, {})
    premium,since,last = (p.before_word(n) for n in (296,440,288))
    count_to = last+least(p.clock-last,WINDOW)
    skip = z.If(last>=since,last-since,0)
    start = z.If(last>=since,last,since)
    count = z.If(count_to>=start,count_to-start,0)
    prove("Funding.owedAt exact slot window and premium magnitude",p.domain_of_cut(),z.And(
        p.ok,p.reg(47)==skip,p.reg(54)==count_to,p.reg(59)==count,p.reg(59)<=WINDOW,
        p.reg(67)==z.If(premium>=CENTER,premium-CENTER,CENTER-premium)))


def rounded_charge():
    # With F <= floor(A*price/UNIT), ceil(F*UNIT/price) cannot exceed
    # A. Zero price uses denominator 1 and gives zero funding.
    amount, price, due, funding, charged = z.Reals("amount price due funding charged")
    dom = z.And(amount>=0,amount<=3*LIMIT,price>0,price<=10**12,due>=0,
                due*UNIT<=amount*price,0<=funding,funding<=due,charged>=0,
                (charged-1)*price<funding*UNIT,funding*UNIT<=charged*price)
    # The polynomial relaxation admits fractional charges. Retain the
    # strict gap first, then use integrality of the emitted u128 quotient.
    prove("Funding ceiling strict gap",dom,
          z.And(due<=MAX,charged<amount+1,funding*UNIT+price-1<2**128),"QF_NRA")
    a,c = z.Ints("accrued_natural charged_natural")
    prove("Funding rounded charge fits accrued balance",z.And(a>=0,c>=0,c<a+1),
          z.And(c<=a,z.Implies(a==0,c==0)))
    prove("Funding zero mark has no charge",z.And(0<=a,a<=3*LIMIT),
          z.And(a*0/UNIT==0,(a*0/UNIT*UNIT+1-1)/1==0))


def balance(project,source):
    room,top,area,due,charged = z.Ints("room top area due charged")
    product = "u128(reg106) * u128(market.mark) / 7200000000000"
    ceiling = "(u128(reg113) * u128(7200000000000) + u128(reg115 - 1)) / u128(reg115)"
    p = Cut(source,"var reg88:u64 = 0","var reg126:u64 = 0",
            {16:room,41:top,87:area},{product:due,ceiling:charged},("market.owed",))
    old,premium,mark = p.before_word(448),p.before_word(296),p.before_word(280)
    accrued = old+z.If(premium>=CENTER,area,-area)
    empty = z.And(*(p.before_word(n)==0 for n in (320,328,336,344)))
    magnitude = z.If(empty,0,z.If(accrued>=CENTER,accrued-CENTER,CENTER-accrued))
    base = p.domain_of_cut(top<=TOP,area<=top*WINDOW,old>=CENTER-2*LIMIT,old<=CENTER+2*LIMIT,
                           mark<=10**12,words(due,charged))
    prove("Price charge operands, sign and empty case",base,z.And(
        p.reg(89)==accrued,p.reg(106)==magnitude,p.reg(109)==z.If(accrued<CENTER,1,0),
        p.reg(113)==least(due,room),p.reg(115)==z.If(mark==0,1,mark)))
    dom = z.And(base,charged<=magnitude)
    residual = least(magnitude-charged,top*WINDOW)
    prove("Price bounded signed fundingOwed",dom,z.And(
        p.ok,p.after_word(448)==CENTER+z.If(accrued<CENTER,-residual,residual)))
    return observations(project,"funding_left",2,
        {"accrued":accrued,"charged":charged,"limit":top*WINDOW,"empty":z.If(empty,1,0),
         "balances.key":p.meta["market"]["key"],"balances.owed":old},
        {"balances.owed":p.after_word(448)},None,dom,"Price.left")


def direction(source):
    rises,shorts,moved,fee = z.Ints("rises shorts moved fee")
    p = Cut(source,"var reg126:u64 = 0","var reg138:u64 = 0",
            {5:rises,109:shorts,31:moved,113:fee},{})
    dom = p.domain_of_cut(rises<=1,shorts<=1,moved+fee<=MAX)
    gain = z.If(rises==1,moved,-moved)+z.If(shorts==1,fee,-fee)
    prove("Price long and short direction, including zero gain",dom,z.And(
        p.ok,p.reg(127)>=0,p.reg(127)<=1,p.reg(132)==z.If(gain>=0,gain,-gain),
        z.If(p.reg(127)==1,p.reg(132),-p.reg(132))==gain))


def additivity():
    # The difference in the two accrued amounts is a sum over the second
    # interval. It is bounded by top * WINDOW under Price.UpdatesAddUp.
    x,y,t,u,v,b = z.Ints("early late taken_early taken_late taken_once bound")
    def fits(a):
        return z.And(-b<=a,a<=b)
    def charge(a,paid):
        return z.If(a>=0,z.And(0<=paid,paid<=a),z.And(a<=paid,paid<=0))
    def left(a):
        return z.If(a>b,b,z.If(a< -b,-b,a))
    second = left(x-t)+(y-x)
    dom = z.And(b>=0,fits(x),fits(y),fits(y-x),charge(x,t),charge(second,u),charge(y,v))
    prove("Price UpdatesAddUp after adjacent premium sums",dom,z.And(
        fits(second),t+u+left(second-u)==v+left(y-v)))


def parameters(source):
    quotient = z.Int("top_over_fade")
    p = Cut(source,"let reg37:u64 = market.config / 4294967296","var reg46:u64 = 0",
            {},{"reg41 / reg42":quotient})
    move,cfg = p.before_word(240),p.before_word(272)
    top = least(move,(cfg/2**32)%65536)*100000000
    fade = cfg/2**48
    dom = p.domain_of_cut(move<=1500,words(quotient),quotient<=top)
    prove("Funding cap, fade and zero-fade speed",dom,z.And(
        p.ok,p.reg(41)==top,p.reg(42)==fade,p.reg(44)==z.If(fade==0,0,quotient),
        top<=TOP,p.reg(44)<=top))


def decay(source):
    # distance = |premium|, interval = counted slot span. A positive
    # speed leaves max(distance - speed * skip, 0) at its start.
    speed,skip,distance,interval,whole,product,horizon = z.Ints(
        "speed skip distance interval whole product horizon")
    p = Cut(source,"var reg68:u64 = 0",
            "let reg82:u64 = u64((u128(reg69) * u128(reg76)) % 18446744073709551616)",
            {44:speed,47:skip,67:distance,59:interval},
            {"reg67 / reg44":whole, f"u64((u128(reg44) * u128(reg47)) % {MOD})":product%MOD,
             "reg78 / reg44":horizon})
    # For the floor cut, skip exceeds floor(distance/speed) precisely
    # when its product exceeds distance. This also covers speed zero.
    dom = p.domain_of_cut(speed<=TOP,distance<=TOP,interval<=WINDOW,product>=0,words(whole,horizon),
                          z.If(speed==0,product==0,(whole<skip)==(product>distance)))
    initial = z.If(product>distance,0,distance-product)
    prove("Funding decay and positive-term horizon",dom,z.And(
        p.ok,p.reg(69)==initial,
        z.Implies(speed>0,p.inputs_at_cut["reg78 / reg44"]["reg78"]==initial+speed-1),
        p.reg(76)==z.If(speed==0,interval,least(interval,horizon)),p.reg(76)<=WINDOW))


def progression(source):
    # With n positive terms, speed*(n-1) < distance. The progression's
    # twice-discount is even because n and n-1 are consecutive.
    d,s,n = z.Reals("initial speed terms")
    dom = z.And(s>=0,d>=0,d<=TOP,s<=TOP,n>=1,n<=WINDOW,s*(n-1)<=d)
    prove("Funding triangle and rectangle bounds",dom,z.And(
        s*n<=LIMIT,s*n*(n-1)<=d*n,d*n<=LIMIT,
        (n+1)*(2*d-s*n)==n*(2*d-s*(n-1))+2*(d-s*n)), "QF_NRA")
    a,b = z.Reals("a b")
    for x in (2*a,2*a+1):
        even = z.If(x==2*a,a-1,a)
        prove("Funding even progression numerator",z.And(a>=0,b>=0),
              b*x*(x-1)==2*b*a*(2*even+1),"QF_NRA")
    count,rectangle,first,triangle = z.Ints("count rectangle speed_count triangle")
    product = f"u64((u128(reg83) * u128(reg84)) % {MOD})"
    cut = Cut(source,"let reg82:u64 = u64((u128(reg69) * u128(reg76)) % 18446744073709551616)",
              "var reg88:u64 = 0",{76:count},
              {f"u64((u128(reg69) * u128(reg76)) % {MOD})":rectangle,
               f"u64((u128(reg44) * u128(reg76)) % {MOD})":first,product:triangle})
    facts = cut.domain_of_cut(count<=WINDOW,words(rectangle,first,triangle),rectangle<=LIMIT,
                              triangle<=rectangle,triangle%2==0,
                              z.Implies(count==0,z.And(first==0,rectangle==0)))
    env = cut.inputs_at_cut[product]
    prove("Funding progression arithmetic and zero count",facts,z.And(
        cut.ok,env["reg83"]==first,env["reg84"]==z.If(count==0,MAX,count-1),
        2*cut.reg(87)==2*rectangle-triangle,cut.reg(87)<=LIMIT))


def verify(project):
    build = json.loads((project/"build.json").read_bytes())
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["4"]
    raw = (project/"signed_update.root").read_bytes()
    digest = sha256(raw).hexdigest()
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER and
            row["generated"] and not row["linked_only"] and row["output"]=="signed_update.root" and
            row["source_sha256"]==build["bindings"]["4"]["source"]==digest, "price source binding")
    source = raw.decode("ascii")
    full = Price(source)
    prove("Price authorization for cuts",z.And(*full.domain),full.prefix==required(full))
    contracts, failures = [], []
    for check,args in ((budget,(source,)), (parameters,(source,)), (timing,(source,)),
                       (decay,(source,)), (progression,(source,)), (rounded_charge,()),
                       (balance,(project,source)), (direction,(source,)), (division,()),
                       (side,(project,source,False)), (side,(project,source,True)),
                       (cancellation,()), (additivity,())):
        try:
            result = check(*args)
            if result is not None:
                contracts.append(result)
        except Exception as error:
            error.add_note(check.__name__)
            failures.append(error)
    if failures:
        raise ExceptionGroup("Price source cuts",failures)
    require(len(contracts)==3,"expected both sides and the funding balance")
    return dict(selector=4,source_sha256=digest,scope=__doc__,
                target="Cranks.Price.Effect, DownAndUpCancel, UpdatesAddUp",
                contracts=contracts, formal_equivalence=False,
                assumptions=["Typed loader, checked semantics and price authorization prefix",
                             "Local consequences of Positions.Limits for the participating fields",
                             "Exact products, Euclidean quotients and reduced residues at the named cuts",
                             "Adjacent premium intervals and the upstream cap hypotheses for UpdatesAddUp"],
                limitations=["Local cut obligations, not a single end-to-end theorem",
                             "No reachability, compiler, rollback or ELF proof"])
