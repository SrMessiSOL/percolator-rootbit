"""Sufficient admission through two scalar parts of the Offer calls.

11 and 23 use the Sane heldIn, Limits and ShareKept clauses on the entry
market. A positive net opening uses the corresponding Fits premises.
An 11 reduction uses only the two old opposing quantities. Derive the
contract, raw-unit and notional checks before assuming any of them.
15 uses the selected side, CanBeTaken lock shortfall, market terms and
one nonzero request. Compare every inlined shareUp, smallestPiece and
enoughFor and the Allowed quantity check, including saturation.

The claims use decoded records, the generated scalar integer semantics
and exact Euclidean cuts at widened products and quotients. Composition
with the traversal, the rest of the economic path and the interpretation
of the Lean predicates is external to these local implications.
"""
from hashlib import sha256
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_market_limits import FILL, OI, RAW, POS, NOTIONAL, high, occurrence, scalar
from current_trading import chunk, observe
from rootbit_observations import observations
from source_offer import PINS, shape
from source_walk_close import Fragment


TARGETS = {
    11: ["TradeOp11.TradingWorks", "TradeOp11.ReducingAtTheMarkWorks"],
    15: ["TakeoverText.Works"],
    23: ["TradeOp23.AnsweredTradesWork"],
}
W = MAX + 1


def conversions():
    # First prove bounds on the mathematical quotients. None of the
    # post-trade values, even the floor on issuance, are assumed words.
    c,u,h,k,r,a,t,d = z.Reals("oi units had held removed added retired issued")
    base = z.And(0 <= c,c <= OI,c <= u,u <= RAW,0 <= h,h <= u)
    held = z.And(base,k >= 0,z.If(c == u,k == h,
                 z.And(k*u <= h*c,h*c < (k+1)*u)))
    prove("Offer held before conversion",held,z.And(
          k <= c,k <= h,k*u <= h*c,h+c < u+k+1),"QF_NRA")
    # Ceiling for a partial close, all the old units for a full close.
    # The last fractional unit also goes if the old count was zero.
    prove("Offer partial close uses at most the row",z.And(
          base,0 <= r,r <= k,k*u <= h*c,c > 0,t >= 0,
          (t-1)*c < r*u,r*u <= t*c),
          z.And(t < h+1,t+c < u+r+1),"QF_NRA")
    prove("Offer issue before narrowing",z.And(
          base,c > 0,a >= 0,d*c <= a*u,a*u < (d+1)*c),a < d+1,"QF_NRA")
    # For counts, a strict bound x < y + 1 is x <= y.
    i,j = z.Ints("x y")
    prove("Offer integral bounds",i < j+1,i <= j)
    prove("Offer selected full retirement and shortcut issue",z.And(
          base,c > 0,k*u <= h*c,r >= 0,r <= k,a >= 0,
          z.If(k == r,t == h,r*u <= t*c),z.If(z.Or(a == 0,c == u),d == a,d*c <= a*u)),
          z.And(r*u <= t*c,d*c <= a*u),"QF_NRA")
    post = c-r+a
    raw = u-t+d
    prove("Offer rounded moves never increase the raw ratio",z.And(
          base,c > 0,r >= 0,r <= c,a >= 0,r*u <= t*c,d*c <= a*u),
          raw*c <= u*post,"QF_NRA")
    v,n = z.Reals("post_raw post_oi")
    prove("Offer non-growth including winddown",z.And(
          base,c > 0,n <= c,v*c <= u*n),v <= u,"QF_NRA")
    prove("Offer active ShareKept bounds growth in units",z.And(
          base,c > 0,u <= 1000*c,n > c,v*c <= u*n),v-u <= 1000*(n-c),"QF_NRA")
    prove("Offer conversion product room",z.And(base,0 <= a,a <= MAX),
          a*u+c < W*W,"QF_NRA")
    price = z.Real("mark")
    prove("Offer previous notional covers no-growth",z.And(
          0 <= price,0 <= n,n <= c,c*price <= NOTIONAL*POS),
          n*price <= NOTIONAL*POS,"QF_NRA")


def split(tag,lines):
    # Indices are those used by current_market_limits.trade_header.
    # This direction starts without the success of the split.
    shift,n,hl,hs,_,_,quantity = FILL[tag]
    q,l,s,live = z.Ints("quantity long short live")
    code = (chunk(lines,44+shift,50)+chunk(lines,69+n,6)
            +chunk(lines,215+n,32)+chunk(lines,237+n,24))
    part = scalar(code,{quantity:q,hl:l,hs:s,4:live})
    closed = least(q,least(s,l))
    handed = least(q-closed,high(s,l)-closed)
    opened = q-closed-handed
    base = z.And(words(q,l,s,live),q > 0,live <= 1)
    fits = z.Implies(opened > 0,live == 1)
    if tag == 11:
        prove("Offer reduction needs no opening premise",z.And(base,q <= l,q <= s),
              z.And(closed == q,handed == 0,opened == 0,fits))
    prove("Offer split before guards "+str(tag),z.And(base,fits),z.And(
          part.ok,*part.flags,part[47+shift] == closed,part[52+shift] == handed,
          part[53+shift] == opened,(part[69+n] == 1) == (opened == 0),
          part[217+n] <= l,part[238+n] <= s,
          part[220+n]-part[217+n] == opened-closed,
          part[240+n]-part[238+n] == opened-closed))


def move(project,tag,lines,short):
    _,delta,hl,hs,sl,bs,_ = FILL[tag]
    n = delta+20*short
    oi,raw = ("step_read_"+str(i+3*short) for i in (1,2))
    held,had = (hs,bs) if short else (hl,sl)
    c,u,h,k,r,a,t,d = z.Ints("oi units had held removes adds ceil_removed floor_added")
    label = f"Offer {tag} "+("short" if short else "long")
    live,opened,closed = z.Ints("live opened closed")
    post = c-r+a
    # Only a net increase needs Fits. In particular, a handover while
    # winding down does not need ShareKept. No division occurs when
    # c=0, even if a dust position still has raw units.
    entry = z.And(words(c,u,h,k,r,a,live,opened,closed),live <= 1,
          c <= u,c <= OI,u <= RAW,h <= u,k <= c,r <= k,h+c <= u+k,
          a-r == opened-closed,z.Implies(z.And(live == 1,c > 0),u <= 1000*c),
          z.Implies(opened > 0,z.And(live == 1,post <= OI,z.Implies(c == 0,u == 0))))
    prove(label+" Fits before division",entry,z.And(
          0 <= post,post <= OI,z.Implies(r != k,c > 0),
          z.Implies(z.And(a > 0,u != c),c > 0),
          z.Implies(z.And(a > r,c > 0),u <= 1000*c)))
    taken = z.If(r == k,h,t)
    issued = z.If(z.Or(a == 0,c == u),a,d)
    # For a positive c, conversions() proves exactly these linear
    # projections of the two Euclidean divisions and their ratio.
    # Leave the unused quotient unconstrained on either shortcut.
    cuts = z.And(z.Implies(r != k,z.And(t >= 0,t <= h,t+c <= u+r)),
                 z.Implies(z.And(a > 0,c != u),d >= a),
                 z.Implies(c > 0,issued-taken <= z.If(a <= r,0,1000*(a-r))))
    domain = z.And(entry,cuts)
    prove(label+" both narrowings before any require",domain,z.And(
          taken <= h,taken+c <= u+r,issued >= a,words(taken,issued),
          0 <= u-taken+issued,u-taken+issued <= RAW))
    code = chunk(lines,221+n,46)
    plus = f"u128(calc{220+n}) * u128({raw}) / u128({oi})"
    minus = f"(u128(calc{217+n+short}) * u128({raw}) + u128({oi} - 1)) / u128({oi})"
    code = occurrence(occurrence(code,plus,"u128(issue)"),minus,"u128(take)")
    p = scalar(code,{oi:c,raw:u,held:k,had:h,217+n+short:r,220+n:a,"take":t,"issue":d})
    prove(label+" generated movement",domain,z.And(
          p.ok,*p.flags,p[231+n] == taken,p[227+n] == issued,
          p[233+n] == post,p[235+n] == u-taken+issued,p[235+n] <= RAW))
    return observe(project,"market_limits_fill",4,
          dict(removes=r,adds=a,taken=taken,issued=issued),dict(oi=c,raw=u),
          dict(oi=p[233+n],raw=p[235+n]),domain,label+" sufficient admission")


def cap(tag,lines):
    n = FILL[tag][1]
    code = occurrence(chunk(lines,258+n,25),
                      f"u128(calc{258+n}) * u128(step_read_13)","u128(product)")
    l,s,limit,opened,product = z.Ints("post_long post_short limit opened product")
    no = z.If(opened == 0,1,0)
    p = scalar(code,{233+n:l,253+n:s,69+n:no,"step_read_19":limit,"product":product})
    # Either Fits covers both new notionals or neither side increases.
    # Ceil(n*mark/POS)<=NOTIONAL iff the numerator is <=NOTIONAL*POS.
    x = z.Int("numerator")
    prove("Offer notional equivalent "+str(tag),x >= 0,
          ((x+POS-1)/POS <= NOTIONAL) == (x <= NOTIONAL*POS))
    prove("Offer post OI and notional admission "+str(tag),z.And(
          words(l,s,limit,opened),l <= OI,s <= OI,
          z.Implies(opened > 0,z.And(l <= limit,s <= limit)),
          0 <= product,product <= NOTIONAL*POS),z.And(
          p.ok,*p.flags,p[258+n] == high(l,s),p[260+n] == (product+POS-1)/POS))


def share_up(a,b,d):
    # Impl/Settle.shareDown and shareUp. Both products in the equality
    # are UInt64, even though the product in the quotient is widened.
    q = z.If(d <= (a*b)/W,MAX,(a*b)/d)
    return z.If(z.Or(q == MAX,(q*d)%W == (a*b)%W),q,q+1)


def share_blocks(lines,registers):
    x,y,hi,d,q = z.Reals("x y hi den quotient")
    prove("Offer 15 shareUp high limb",z.And(
          words(x,y),hi >= 0,hi*W <= x*y,x*y < (hi+1)*W),
          z.And(x*y < W*W,hi <= MAX),"QF_NRA")
    prove("Offer 15 shareUp live division",z.And(
          words(x,y,d),hi >= 0,x*y < (hi+1)*W,hi+1 <= d,q >= 0,q*d <= x*y),
          z.And(d > 0,q < W),"QF_NRA")
    # h is the high-limb register, output is h+12. Source coordinates
    # are zero-based. Keep exact dataflow across the nested operations.
    sites = ((1111,61,"read_16","10000","read_15"),
             (1145,74,"calc73","1000000","read_13"),
             (1207,95,"calc91","10000","calc94"),
             (1241,108,"calc107","1000000","read_13"),
             (1301,129,"calc128","10000","calc94"),
             (1335,142,"calc141","1000000","read_13"))
    hi,d,q,left,right = z.Ints("hi den quotient left_low right_low")
    for at,h,a,b,den in sites:
        code = lines[at:at+34]
        prod = f"u128({a}) * u128({b})"
        # Abstract only exact widened expressions. The comparison, both
        # guards, casts, low-word equality and increment still execute.
        for i,expr,name in (
                (0,f"u64({prod} / {W})","hi"),
                (6,f"{prod} / u128({den})","quotient"),
                (15,f"u64((u128(calc{h+4}) * u128({den})) % {W})","left_low"),
                (16,f"u64(({prod}) % {W})","right_low")):
            require(code[i].endswith(" = "+expr),"15 shareUp expression "+str(at+i))
            code[i] = code[i][:-len(expr)]+name
        f = Fragment(code,{den:d,"hi":hi,"quotient":q,"left_low":left,"right_low":right})
        floor = z.If(d <= hi,MAX,q)
        expected = z.If(z.Or(floor == MAX,left == right),floor,floor+1)
        prove("Offer 15 full shareUp "+str(at),z.And(words(hi,d,left,right),
              z.Implies(hi < d,words(q))),z.And(f.ok,*f.flags,
              f[h+4] == floor,f[h+12] == expected,words(expected)))
        registers["calc"+str(h+12)] = share_up(registers[a],int(b),registers[den])


def takeover(project,lines):
    # The fired row's long flag is taken from the loser's position.
    # Prove the uncut flag rather than assuming an arbitrary rounding.
    c,u,h,k = z.Ints("contracts units basis floor_held")
    long = z.Bool("long")
    zero = z.IntVal(0)
    entry = z.And(words(c,u,h,k),c <= u,u <= RAW,h > 0,h <= u,k <= c,
                  z.If(c == u,h,k) > 0)
    code = occurrence(lines[1074:1111],"u128(calc55) * u128(calc53) / u128(calc54)",
                      "u128(floor_held)")
    # Leave the opposite side free, even when it differs from this side.
    other,other_u = z.Ints("other_oi other_raw")
    front = Fragment(code,{"read_1":z.If(long,c,other),"read_2":z.If(long,u,other_u),
          "read_4":z.If(long,other,c),"read_5":z.If(long,other_u,u),
          "fn1_calc5":z.If(long,h,zero),"fn1_calc8":z.If(long,zero,h),"floor_held":k})
    prove("Offer 15 selected side and positive held",z.And(entry,words(other,other_u)),
          z.And(front.ok,*front.flags,front[53] == c,front[54] == u,front[55] == h,
                front[56] == z.If(c == u,1,0),front[59] == z.If(c == u,h,k)))
    mark,rate,fee,minimum,mm,lock = z.Ints("mark mmBps liqFeeBps minMm mm lock")
    round_up = z.If(c == u,6,6+2*(mark/POS))
    gap = rate-fee
    short = mm-lock
    money = short+round_up
    terms = z.And(words(mark,rate,fee,minimum,mm,lock,c,u),c <= u,mark > 0,
                  mark <= 10**12,fee <= rate,rate <= 10000,lock < mm,mm <= 2**57)
    # First show what flows between the shareUp calls. Abstract priced
    # and helps uniformly over ALL pair results, including MAX.
    priced,helps = z.Ints("priced helps")
    mid = Fragment(lines[1179:1207]+lines[1275:1301],
          {56:z.If(c == u,1,0),"read_13":mark,"read_15":rate,"read_27":fee,
           86:priced,120:helps,"read_39":mm,"read_41":lock})
    smallest = z.If(rate <= fee,MAX,high(z.IntVal(1),high(priced,helps)))
    prove("Offer 15 actual rounding, deficit and smallestPiece",
          z.And(terms,words(priced,helps)),z.And(mid.ok,*mid.flags,
          mid[90] == round_up,mid[91] == round_up,mid[94] == gap,mid[127] == short,
          mid[128] == money,words(money,round_up,gap,smallest),smallest > 0,
          mid[126] == smallest))
    registers = {"read_13":mark,"read_15":rate,"read_16":minimum,
                 "calc91":round_up,"calc94":gap,"calc128":money}
    share_blocks(lines,registers)
    def contracts(amount,bps):
        return share_up(share_up(amount,10000,bps),POS,mark)
    actual = z.substitute(smallest,(priced,registers["calc86"]),(helps,registers["calc120"]))
    expected = z.If(rate <= fee,MAX,high(z.IntVal(1),high(
                    contracts(minimum,rate),contracts(round_up,gap))))
    require(z.eq(actual,expected) and z.eq(registers["calc154"],contracts(money,gap)),
            "15 Hit.smallest and Hit.enough nested operands")

    # Specialize the following universal result at those two outputs.
    # checked shareUp and mid above establish their word bounds and
    # positive smallest, including mmBps == liqFeeBps.
    small,enough,held,asked,count = z.Ints("smallest enough held asked count")
    dom = z.And(words(small,enough,held,asked),small > 0,asked > 0,held > 0,
                count >= 1,count <= 16)
    amount = high(small,enough)
    needed = z.If(held-amount <= small,held,amount)
    qty = least(needed,asked)
    allowed = z.Or(qty == needed,z.And(small <= qty,small <= (held-qty)/2))
    flags = count*65536
    p = Fragment(lines[1369:1421]+lines[3517:3523],
                 {59:held,126:small,154:enough,"leg_value":asked,"st_flags":flags})
    prove("Offer 15 Allowed piece both ways",dom,z.And(*p.flags,p.ok == allowed,
          p[161] == needed,p[163] == qty,qty > 0,qty <= held,p[757] == flags+1))
    return observations(project,"takeover_path_piece",3,
          {"asked":asked,"held":held,"smallest":small,"enough":enough,
           "balances.key":zero,"balances.flags":flags,"balances.quantity":zero},
          {"balances.flags":p[757],"balances.quantity":p[163]},None,z.And(dom,allowed),
          "Offer 15 one permitted piece",admission=(dom,p.ok))


def verify(project,history):
    conversions()
    contracts,selectors = [],{}
    for tag,targets in TARGETS.items():
        module,pin = PINS[tag]
        source = (project/(module.lower()+".root")).read_bytes()
        k = str(tag)
        require(sha256(source).hexdigest() == pin == history["selectors"][k]["source_sha256"],
                "offer limits source "+k)
        source = source.decode("ascii")
        shape(tag,source)
        if tag == 15:
            lines = [re.sub(r" else \d+$"," else 34",s.strip()).replace("step_","")
                     .replace("fn2_calc","calc") for s in source.splitlines()]
            proofs = [takeover(project,lines)]
        else:
            lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
            split(tag,lines)
            proofs = [move(project,tag,lines,i) for i in (0,1)]
            cap(tag,lines)
        contracts.extend(proofs)
        selectors[k] = dict(source_sha256=pin,targets=targets)
    return dict(targets=[x for group in TARGETS.values() for x in group],selectors=selectors,
                contracts=contracts,scope=__doc__,formal_equivalence=False,whole_call_admission=False)
