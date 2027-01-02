"""TakeoverText.Works, economic guards of the typed selector 15.

Assume Sane, VaultCovers, Distinct, Allowed, TakerIsReady and activeLegs
below 2^63. In particular there is one positive request and y=noPosition.
The ordered lookup, ABI and table proofs supply the matching scan inputs,
the zero free row, both touched rows and the frame for the other positions.
Use current_takeover_path's checked conversion, margin, pool, settlement
and strike-at-mark lemmas at the same generated SSA cuts. The substitutions
below check each explicit economic predicate of the typed trace against
its own operands, including predicates inside conditional divisions.
Composition between the scalar lemmas uses their mathematical conclusions
and the pinned source. This is not a proof of the entry setup, table
coverage, compiler, Lean translation or whole-program equivalence.
"""
from collections import Counter
from hashlib import sha256
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_offer_state import Edges, same
import current_takeover_path as path
from current_takeover_path import CAP, OI, RAW, UNIT, VALUE, excess, high, ok
from source_offer import PINS, shape
from source_walk_close import Fragment


Z = z.IntVal
ZERO = Z(0)
R = MAX+1


def phase(i):
    # Zero-based offsets in the pinned file, as in current_takeover_path.
    if 196<=i<781:
        return "scan"
    if 927<=i<3523:
        return "fill"
    if 3703<=i<3727:
        return "sums"
    if i in (3728,3738):
        return "finish"
    return None


def conjuncts(p):
    if z.is_and(p):
        return set().union(*(conjuncts(x) for x in p.children()))
    return set() if z.is_true(p) else {p.get_id()}


class Guards(Edges):
    def __init__(self,t,source,tag=15):
        super().__init__(tag,t)
        self.raw = [s.strip() for s in source.splitlines()]
        self.sites = {(n,tuple(j)):i for i,((n,j),kind) in
                      enumerate(zip(t.guard_sites,t.guard_kinds,strict=True)) if kind=="require"}
        require(set(self.guards)==set(self.sites),"typed 15 predicate inventory")
        self.instances = Counter()
        self.bound = set()

    def operand(self,name,term,row,g):
        if name.isdigit():
            same(term,Z(int(name)),"guard constant")
        elif name.startswith("st_"):
            # The only fill assignment occurs at the end of the body.
            event = self.get("set",name,row)[-1]
            require(g.line<event.line,"carry used after write")
            same(event.before,term,"actual incoming "+name)
        elif re.fullmatch(r"finish[01]sum[012]",name):
            event = self.one("set",name,row)
            require(g.line+1==event.line,"guarded rescan")
            same(event.before,term,"before sum")
        elif self.get("let",name,row):
            event = self.one("let",name,row)
            require(event.line<g.line,"late operand")
            same(term,event.value,"let "+name)
        else:
            start = self.one("var",name,row)
            writes = self.get("set",name,row)
            require(start.line<g.line and all(w.line<g.line for w in writes),
                    "incomplete scalar "+name)
            self.merged(start.value,[(w.path,w.value) for w in writes],term,name,g.path)

    def check(self,key,kind):
        line,row = key
        g = self.guards[key]
        idx = self.sites[key]
        cond = g.value if z.is_true(g.path) else z.Implies(g.path,g.value)
        same(self.trace.conditions[idx],cond,"detached require")
        gate = (self.one("let",{"scan":"arg0","fill":"step_tail_0"}[kind],row).path
                if kind in ("scan","fill") else z.BoolVal(True))
        require(conjuncts(gate)<=conjuncts(g.path),"predicate outside visit")
        # All explicit comparisons here have at most two varying leaves.
        # Keep large trace terms opaque. Match the operator, constants,
        # subtraction order and actual defining events, then instantiate.
        text = self.raw[line-1]
        match = re.fullmatch(r"require (\w+) (==|!=|>=|<=|>|<) (.+) else \d+",text)
        require(match is not None,("comparison",text))
        left,op,right = match.groups()
        right = right.replace(f"u128({MAX})",str(MAX))
        sub = right.startswith(f"{MAX} - ")
        if sub:
            right = right.split(" - ")[1]
        a,b = g.value.children()
        # z3py can put a literal on the left when the literal is an
        # IntNumRef. Preserve the actual order in the instantiated goal.
        rev = {"==":"==","!=":"!=","<=":">=",">=":"<=","<":">",">":"<"}
        cmp = {"==":z.Z3_OP_EQ,"!=":z.Z3_OP_DISTINCT,"<=":z.Z3_OP_LE,
               ">=":z.Z3_OP_GE,"<":z.Z3_OP_LT,">":z.Z3_OP_GT}
        swap = (not z.is_app_of(g.value,cmp[op]) or
                (op in ("==","!=") and right.isdigit() and not z.eq(b,Z(int(right)))))
        if swap:
            a,b = b,a
        if sub:
            require(z.is_app_of(b,z.Z3_OP_SUB),"checked addition")
            b = b.arg(1)
        x,y = z.Ints("guard_x guard_y")
        self.operand(left,a,row,g)
        self.operand(right,b,row,g)
        rhs = Z(MAX)-y if sub else y
        u,v = (rhs,x) if swap else (x,rhs)
        predicate = {"==":u==v,"!=":u!=v,"<=":u<=v,">=":u>=v,
                     "<":u<v,">":u>v}[rev[op] if swap else op]
        same(z.substitute(predicate,(x,a),(y,b)),g.value,"substitution "+text)
        self.instances[kind] += 1
        self.bound.add(idx)

    def all(self):
        for i,line in enumerate(self.raw):
            kind = phase(i)
            if kind and line.startswith("require "):
                n = {"scan":16,"fill":16,"sums":8,"finish":1}[kind]
                for j in range(n):
                    self.check((i+1,(j,) if n>1 else ()),kind)
        require(len(self.bound)==sum(phase(k-1) is not None for k,_ in self.guards),
                "15 incomplete scalar schedule")
        return dict(instances=dict(self.instances),merges=self.cut_count,
                    sites=sorted({self.trace.guard_sites[i][0] for i in self.bound}))


def clocks_and_inputs(e):
    # Link both visits to the same pre-fill portfolio headers and market.
    t = e.trace
    for h,role in enumerate(("taker","loser")):
        for name,field in zip(("cap","lock","mm","im"),("cash","locked","mm","im"),strict=True):
            key = name+("T","L")[h]
            old = t.initial[role+"."+field]
            same(e.one("let","input_"+key).value,old,"15 header "+key)
            same(e.one("var","st_"+key).value,old,"15 initial purse")
    same(e.one("let","input_len").value,t.wire_len,"15 wire length")
    for name in ("flags","gains","other"):
        same(e.one("var","st_"+name).value,ZERO,"15 scan base")
    for i in range(16):
        row = (i,)
        for n,k in ((13,13),(14,14),(15,15),(16,16),(17,17),(18,25),(19,26)):
            same(e.one("let","read_"+str(n),row).value,
                 e.one("let","step_read_"+str(k),row).value,"15 same market terms")
        for n,key in ((13,"markPrice"),(14,"imBps"),(15,"mmBps"),(16,"minMm"),
                      (25,"lastOracleSlot"),(26,"maxStaleness"),(27,"liqFeeBps")):
            same(e.one("let","step_read_"+str(n),row).value,
                 t.initial[f"market[{i}]."+key],"15 market "+key)
        value = e.one("let","arg0",row).value
        same(e.one("let","step_tail_0",row).path,z.And(i<t.length,value!=ZERO),
             "15 exact hit")
        for n,key in enumerate(("gains","other","flags"),2):
            scan,fill = e.get("set","st_"+key,row)
            same(scan.before,e.one("let","arg"+str(n),row).value,"15 prior prefix")
            e.local(row,{"gains":149,"other":166,"flags":178}[key],scan.value,
                    scan.path,"fn2_calc")
            if key=="flags":
                e.local(row,757,fill.value,fill.path)
            else:
                same(fill.value,fill.before,"15 stable credit or gain")
        # The oracle time used in scan is still current in the fill.
        slot = e.one("set","st_slot",row)
        same(slot.value,slot.before,"15 no clock write")
        same(e.one("let","arg1",row).value,e.one("var","st_slot").value,"15 clock input")
    same(e.one("var","finishstate11").value,t.env["st_flags"],"15 final counter")


def fixed(e):
    # TheseAccounts supplies the decoded markers, exact portfolio sizes
    # and exchange links. Owner equality and wire size are in Allowed.
    # A signer is a setup constraint, not an extra body require.
    t = e.trace
    n,wire = z.Ints("market_count instruction_length")
    p = z.IntVector("portfolio_size",2)
    base = z.And(n>=1,n<=16,wire==1+8*n,p[0]==904,p[1]==904)
    prove("15 TheseAccounts lengths",base,z.And(wire>=1+n*8,p[0]==904,p[1]==904))
    inputs = t.initial
    values = [inputs["tag"]==Z(15),inputs["dex.marker"]==Z(1480934480),
              inputs["loser.size"]==Z(904),inputs["loser.marker"]==Z(1330398800),
              inputs["taker.size"]==Z(904),inputs["taker.marker"]==Z(1330398800),
              inputs["loser.exchange"]==inputs["dex.key"],inputs["taker.exchange"]==inputs["dex.key"],
              inputs["taker.holder"]==inputs["owner.key"],t.wire_len>=Z(1)+t.length*8]
    for n,value in enumerate(values,9):
        guard = e.guards[n,()]
        require(z.is_true(guard.path),"15 conditional account filter")
        same(guard.value,value,"15 initial guard "+str(n))
        same(t.conditions[e.sites[n,()]],value,"15 account condition")
    return list(range(9,19))


def scan(lines):
    # The same position selects its index, OI and basis before the
    # contractsUp, margin and settled checks of path.values/margins.
    long,short,K,J,C,D,B,E = z.Ints("long short K J C D B E")
    pre = z.And(words(long,short,K,J,C,D,B,E),z.Or(long==0,short==0))
    for role in range(2):
        n = 48*role
        start = 196+164*role
        f = Fragment(lines[start:start+46],{f"fn{role}_calc5":long,f"fn{role}_calc8":short,
             **dict(zip(("read_"+str(i) for i in range(2,8)),(K,C,B,J,D,E),strict=True))})
        def pick(l,s):
            return z.If(long!=0,l,z.If(short!=0,s,0))
        prove("15 scan UpToDate inputs "+str(role),pre,z.And(ok(f),
              f[4+n]==pick(K,J),f[6+n]==pick(C,D),f[8+n]==pick(B,E),f[9+n]==long+short))

    # Allowed.Priced constrains the taker only. Hit.gains counts all of
    # the loser's gain when active and Young, including an unpaid flat row.
    slot,last,age,mark,status,lend,marker,pad = z.Ints("slot last age mark status lend marker pad")
    header = marker+status*2**32+pad*2**40+lend*2**48
    dom = z.And(words(slot,last,age,mark,status,lend,marker,pad),marker<2**32,
                status<256,pad<256,lend<=10000)
    a = Fragment(lines[524:531],{"read_17":header})
    b = Fragment(lines[927:934],{"read_17":header})
    active = z.If(status==0,1,0)
    # Expose the three Euclidean decompositions separately. A single
    # mixed mod/div query over the packed word was timing out. Prove
    # each remainder bound, then instantiate the general quotient law.
    facts = []
    upper = status+256*pad+65536*lend
    low = marker+status*2**32+pad*2**40
    for value,d,whole,part in ((header,2**48,lend,low),(header,2**32,upper,marker),
                               (upper,256,pad+256*lend,status)):
        x,q,r = z.Ints("packed_word quotient remainder")
        premise = z.And(x==d*q+r,q>=0,0<=r,r<d)
        result = z.And(x/d==q,x%d==r)
        prove("15 header Euclidean division "+str(d),premise,result)
        terms = [(x,value),(q,whole),(r,part)]
        prove("15 header radix bounds "+str(d),dom,z.substitute(premise,*terms))
        facts.append(z.substitute(result,*terms))
    prove("15 common scan/fill lending and active",z.And(dom,*facts),z.And(ok(a),ok(b),
          a[97]==lend,b[1]==lend,a[100]==active,b[4]==active),timeout_ms=60_000)
    n,prior,gain,live = z.Ints("visited prefix gain live")
    young = z.And(mark>0,slot<=last+age)
    priced = z.Implies(z.And(live==1,long+short!=0),young)
    p = Fragment(lines[653:699]+lines[751:781],{100:live,"read_13":mark,"read_18":last,
           "read_19":age,"arg1":slot,"arg2":least(prior,MAX),"arg4":n*UNIT,
           "fn0_calc5":long,"fn0_calc8":short,"read_30":gain})
    total = prior+z.If(z.And(live==1,young),gain,0)
    lead = z.And(words(mark,slot,last,age,gain,long,short),prior>=0,n>=0,n<16,
                 z.Or(live==0,live==1),priced)
    prove("15 Priced excludes stale bit and gives saturated Hit.gains",lead,
          z.And(ok(p),p[149]==least(total,MAX),p[178]==(n+1)*UNIT,
                (p[143]==1)==young))

    # Compose the two visits even at zero-amount markets before or after
    # the hit. The scan counts every passed market. The second pass sets
    # the low word once. A skipped line preserves all four carries.
    count,prefix,hits,request,step = z.Ints("count prefix hits request step")
    present = step<count
    selected = z.And(present,request!=0)
    first = z.If(present,prefix+1,prefix)
    after = z.If(selected,hits+1,hits)
    allowed = z.And(count>=1,count<=16,step>=0,step<16,words(request),
                    prefix==least(step,count),0<=hits,hits<=1,after<=1)
    prove("15 paired prefix for the singleton filtered request",allowed,z.And(
          first==least(step+1,count),
          z.Implies(selected,hits==0),hits>=0,after<=1,
          z.If(selected,count*UNIT+hits+1,count*UNIT+hits)==count*UNIT+after))


def request(lines):
    n,mark,last,age,slot,units,gain,gains = z.Ints("n mark last age slot units gain gains")
    cash,locked,total,mm,lock = z.Ints("capital locked totalMM mm lock")
    allowed = z.And(n>=1,n<=16,words(mark,last,age,slot,units,gain,cash,locked,total,mm,lock),
          mark>0,slot<=last+age,units>0,gains>=0,lock<=locked,cash+locked<=MAX,
          lock<mm,mm<=CAP,z.Or(cash==0,lock==mm),
          z.Or(cash+locked+gains<total,cash+lock+gain<mm*3/5))
    for long in (True,False):
        p = Fragment(lines[930:934]+lines[954:1078],{3:ZERO,"st_flags":n*UNIT,
            "st_slot":slot,"read_13":mark,"read_25":last,"read_26":age,
            "st_capL":cash,"st_lockL":locked,"read_41":lock,"read_38":gain,
            "read_39":mm,"st_mmL":total,"st_gains":least(gains,MAX),
            "fn0_calc5":ZERO,"fn0_calc8":ZERO,
            "fn1_calc5":units if long else ZERO,"fn1_calc8":ZERO if long else units})
        prove("15 Allowed and y=noPosition give all hit filters "+str(long),allowed,z.And(
              ok(p),cash==0,p[24]==1,p[42]==1,p[51]==1,p[52]==int(long)))

    # TakeoverWords.smallest and enough are defined by evaluating the
    # program's own two queries. Their six saturating divisions are
    # linked below, including the zero difference in fee and margin.
    held,asks,small,enough = z.Ints("held asks smallest enough")
    bound = high(small,enough)
    needed = z.If(excess(held,bound)<=small,held,bound)
    qty = least(needed,asks)
    domain = z.And(words(held,asks,small,enough),held>0,asks>0,small>=1,1<=n,n<=16,
                    z.Or(qty==needed,z.And(small<=qty,small<=(held-qty)/2)))
    p = Fragment(lines[1369:1421]+lines[3517:3523],{59:held,126:small,154:enough,
                "leg_value":asks,"st_flags":n*UNIT})
    finish = Fragment([s.replace("finishcalc","calc") for s in lines[3727:3739]],
                      {"finishstate11":p[757],"input_len":1+8*n})
    prove("15 Allowed exact quantity, flag and finish predicates",domain,
          z.And(ok(p),p[161]==needed,p[163]==qty,qty>0,qty<=held,p[757]==n*UNIT+1,
                ok(finish),finish[19]==1,finish[24]==1+8*n))


def divisions(lines):
    # Every saturating division, including both credits. Keep its actual
    # source operands. First prove the high-limb test, then instantiate
    # the integer quotient cut in the original control flow.
    a,b,d,q = z.Reals("first second den floor")
    prove("15 high limb bounds the exact floor",z.And(words(a,b,d),a*b<R*d,
          0<=q,q*d<=a*b),z.And(d>0,q<R),"QF_NRA")
    prod,den,floor,mul,rem = z.Ints("product den floor low_product remainder")
    terms = ((714,"read_23","calc154","read_11"),(1111,"read_16","10000","read_15"),
             (1145,"calc73","1000000","read_13"),(1207,"calc91","10000","calc94"),
             (1241,"calc107","1000000","read_13"),(1301,"calc128","10000","calc94"),
             (1335,"calc141","1000000","read_13"),(3470,"calc651","calc740","calc362"))
    for at,x,y,name in terms:
        term = f"u128({x}) * u128({y})"
        code = list(lines[at:at+11])
        dest = int(code[1].split(":")[0].split("calc")[1])
        require(code[0].endswith(f"u64({term} / {R})") and
                code[6].endswith(f"{term} / u128({name})"),"15 exact saturating division")
        code[0] = code[0].replace(term,"u128(product)")
        code[6] = code[6].split(" = ")[0]+" = u128(quotient)"
        p = Fragment(code,{"product":prod,"quotient":floor,name:den})
        pre = z.And(0<=prod,prod<=MAX**2,words(den),
                    z.Implies(prod<R*den,words(floor)))
        down = z.If(prod>=R*den,MAX,floor)
        prove("15 checked shareDown "+str(at),pre,z.And(ok(p),p[dest]==down,words(p[dest])))
        if at in (714,3470):
            continue
        # The six shareUp sites round on the *low word* of the very
        # same product. Below saturation the remainder is less than R.
        code = list(lines[at+11:at+34])
        test = f"u128(calc{dest}) * u128({name})"
        require(test in code[4] and term in code[5],"15 exact shareUp operands")
        code[4] = code[4].replace(test,"u128(multiple)")
        code[5] = code[5].replace(term,"u128(product)")
        f = Fragment(code,{dest:floor,"multiple":mul,"product":prod})
        pre = z.And(words(floor),0<=prod,prod<=MAX**2,0<=mul,mul<=MAX**2,
                    z.Implies(floor!=MAX,z.And(0<=rem,rem<R,prod==mul+rem)))
        prove("15 shareUp rounding "+str(at),pre,z.And(ok(f),
              f[dest+8]==z.If(z.Or(floor==MAX,rem==0),floor,floor+1)))

    mark,mm,lock,rate,fee,plain,priced,helps = z.Ints(
          "mark mm lock rate fee plain priced helps")
    b = Fragment(lines[1179:1207]+lines[1275:1301],{56:plain,"read_13":mark,
            "read_15":rate,"read_27":fee,86:priced,120:helps,"read_39":mm,"read_41":lock})
    pre = z.And(words(mark,mm,lock,rate,fee,plain,priced,helps),mark<=10**12,lock<mm,
                mm<=CAP,fee<=rate,rate<=10000,plain<=1)
    rounding = z.If(plain==1,6,6+2*(mark/1000000))
    prove("15 smallestPiece and enoughFor operands",pre,z.And(ok(b),b[91]==rounding,
          b[94]==rate-fee,b[128]==mm-lock+rounding,b[126]>=1,
          b[126]==z.If(rate==fee,MAX,high(1,high(priced,helps)))))


def carry(lines):
    # With a single hit no preceding fill changed these headers.
    # SumsExact expresses each header via at most seven other positions.
    # Losing an underlocked position forces freeL=0 by UpToDate.
    # Use the existing margin and fee cuts, keeping both cap additions
    # and both actual post-fill purses in one implication.
    free,T,I,L,M,J,lock,mm,im,t,i,l,j,nominal,share,credit = z.Ints(
        "free lockedT imT lockedL mmL imL lock mm im newT initialT newL initialL nominal share credit")
    others = z.IntVector("other",7)
    prove("15 size of seven remaining components",z.And(
          *(z.And(0<=v,v<=CAP) for v in others)),z.Sum(others)<=7*CAP)
    funds,flag0,flag1 = z.Ints("vault flag0 flag1")
    pre = z.And(words(free,T,I,L,M,J,lock,mm,im,t,i,l,j,nominal,share,credit,funds,flag0,flag1),
          T<=I,I<=7*CAP,M<=7*CAP,J<=7*CAP,L<=M,lock<mm,mm<=im,im<=CAP,
          I+im<=free+T,free+T+L+lock<=funds,share<=lock,t<=i,i<=im,l<=j,j<=im,
          t<=mm,l<=mm)
    fee = least(nominal,share)
    for long in (True,False):
        direction = Z(int(long))
        debit = Fragment(lines[1441:1453],{175:nominal,181:share,"read_41":lock})
        retained = debit[184]
        before = {183:debit[183],186:direction,193:ZERO if long else retained,
             200:retained if long else ZERO,370:ZERO if long else retained,
             371:retained if long else ZERO,578:t if long else l,588:i if long else j,
             618:l if long else t,628:j if long else i,282:ZERO,334:ZERO,
             448:ZERO,461:ZERO,462:ZERO,663:flag0,678:flag1,750:credit,
             "read_32":ZERO,"read_33":ZERO,"read_34":ZERO,"read_39":mm,
             "read_40":im,"read_41":lock,"st_capL":ZERO,"st_lockL":L+lock,
             "st_mmL":M+mm,"st_imL":J+im,"st_capT":free,"st_lockT":T,"st_mmT":T,"st_imT":I}
        f = Fragment(lines[2914:2932]+lines[3058:3076]+lines[3136:3178]+
                     lines[3213:3255]+lines[3262:3414]+lines[3501:3517],before)
        prove("15 cash, lock and carry on TakerIsReady "+str(long),pre,z.And(
              ok(debit),ok(f),f[686]==0,f[702]==0,f[721]==free+fee-t,
              f[722]==T+t,f[722]==f[699],f[701]==I+i,f[751]==free+T+fee,
              f[755]==0,f[717]<=l,f[717]+f[715]+fee==lock,
              f[715]+f[716]+f[721]+f[722]==free+T+L+lock))


def conversion():
    # Supply path.side and path.held_and_fee from the same quotient,
    # with the full-close override before taking the proportional fee.
    # Genuine products use real inequalities. Strict one-unit gaps
    # become weak inequalities only over the integer register values.
    x,o,b,h,q,a,g,lock,share = z.Reals("raw oi units held piece added removed lock share")
    quantity = z.Int("requested_piece")
    prove("15 positive integer piece is at least one",quantity>0,quantity>=1)
    common = z.And(0<x,x<=b,0<=o,o<=b,1<=q,q<=h,
             h*b<=x*o,x*o<(h+1)*b,a*o<=q*b,q*b<(a+1)*o,
             z.If(q==h,g==x,z.And((g-1)*o<q*b,q*b<=g*o)))
    prove("15 exact floor/ceiling envelopes for both mappings",common,z.And(
          o>0,h<o+1,q<=o,a>0,g>0,a<=g,g<x+1,
          z.Implies(b==o,z.And(x<h+1,h<=x,a<=q,q<a+1,q<=g,g<q+1))),"QF_NRA")
    prove("15 proportional quotient bounded",z.And(0<x,0<=g,g<=x,
          0<=lock,share*x<=lock*g),share<=lock,"QF_NRA")
    lo,hi = z.Ints("lo hi")
    prove("15 integer envelopes",lo<hi+1,lo<=hi)
    # One price and ordered rates on the old and new upper quantities.
    # For ceil ratios, no multiplication by a variable common divisor
    # needs to be approximated.
    y,k,p,r,s,u,v = z.Reals("piece original first_rate other_rate divisor first_ceil second_ceil")
    prove("15 monotone margin and price ceilings",z.And(
          0<=y,y<=k,0<=p,p<=r,s>0,(u-1)*s<y*p,k*r<=v*s),u<v+1,"QF_NRA")
    old,mark,mm,im = z.Reals("oi price mm im")
    prove("15 ordered rates and band fit",z.And(0<=old,old<=OI,0<=mark,mark<=10**12,
          0<=mm,mm<=im,im<=10000,old*mark<=VALUE*10**6),
          z.And(0<=mark*(im-mm),mark*(im-mm)<=10**16),"QF_NRA")


def delta_headers():
    # Eight decoded slots. SumsExact zeroes unused and flat margins.
    # UpToDate plus the ordered margin rates give lock <= mm <= im.
    # No assumption on the slot of the hit, or the order of the rows.
    used,lock,mm,im = (z.IntVector(s,8) for s in ("used","rowLock","rowMM","rowIM"))
    row = [z.And(0<=u,u<=1,0<=l,l<=m,m<=i,i<=CAP*u)
           for u,l,m,i in zip(used,lock,mm,im,strict=True)]
    n,L,M,I = [z.Sum(v) for v in (used,lock,mm,im)]
    common = z.And(*row)
    prove("15 TakerIsReady seven remaining rows",z.And(common,n<8,L==M),
          z.And(L<=I,I<=7*CAP,*(l==m for l,m in zip(lock,mm,strict=True))))

    j = z.Int("hit_slot")
    def part(xs):
        return z.Sum(*(z.If(j==k,v,0) for k,v in enumerate(xs)))
    l,m,i = part(lock),part(mm),part(im)
    pre = z.And(common,0<=j,j<8,l<m)
    prove("15 SumsExact removing the selected loser row",pre,z.And(
          part(used)==1,0<=L-l,L-l<=M-m,M-m<=I-i,I-i<=7*CAP,
          0<=l,m<=i,i<=CAP))

    # Apply VaultCovers to the duplicate-free list consisting of the
    # two portfolio keys and a passed market. Debt of the market is the
    # sum of its four buckets. Unpaid gains are NOT token balances.
    T,F,X,A,B,G,vault = z.Ints("takerLock takerFree loserFree oldMM oldIM hitLock vault")
    lost,old,pool,buffer,rewards,bank = z.Ints(
        "loserLocked initialT pool buffer rewards bankruptcy_buffer")
    dom = z.And(words(T,F,X,A,B,G,vault,lost,old,pool,buffer,rewards,bank),
          T<=old,G<A,A<=B,G<=lost,z.Or(X==0,G==A),old+B<=T+F,
          F+T+X+lost+pool+buffer+rewards+bank<=vault)
    prove("15 Ready, UpToDate and VaultCovers supply carry and funds",dom,z.And(
          X==0,F>=B,F>=A,F+T+(lost-G)+G<=vault,pool+buffer<=MAX,
          X+lost<=MAX,X+G<=MAX))

    # Sane.heldIn applied to the pair. A missing row contributes zero
    # and hence does not need a separate UpToDate premise.
    gain,other,owed,available,active,seen = z.Ints(
        "row_gain opposite_gain owed available active seen")
    upper = z.And(words(gain,other,owed,available,pool,active,seen),active<=1,
                  seen<=1,gain+other<=owed,pool<=available)
    pay = z.If(active==0,0,z.If(owed<=available,gain,excess(pool,owed-gain)))
    prove("15 payable filter includes the missing row",z.And(upper,seen==0,gain==0),
          pay==0)
    prove("15 no gain paid on the hit",z.And(upper,active==1,other==0,pay==0),
          z.If(owed<=available,gain+other,0)==0)


def delta_split(lines):
    # OI stays o. When the last contract goes the retirement is all
    # of x, not ceil(q*b/o). For the other branch the two roundings
    # differ by at most one. Prove enough denominator remains even for
    # a full close with an old fractional residual.
    b,o,x,h,q,a,g = z.Reals("basis oi units held qty issued retired")
    held = z.And(0<o,o<=b,0<x,x<=b,0<q,q<=h,h*b<=x*o,x*o<(h+1)*b)
    issue = z.And(a*o<=q*b,q*b<(a+1)*o)
    prove("15 full retirement has enough remaining basis",z.And(held,issue),
          z.And(x+o<b+h+1,q<a+1),"QF_NRA")
    prove("15 partial order has an integral unit left",z.Int('a')<z.Int('b'),
          z.Int('a')+1<=z.Int('b'))
    prove("15 partial retirement rounding gap",
          z.And(held,issue,q+1<=h,(g-1)*o<q*b,q*b<=g*o),
          z.And(g<a+2,g<x),"QF_NRA")
    B,C,X,H,Q,A,G = z.Ints("basis oi units held qty issued retired")
    post = B-G+A
    base = z.And(words(B,C,X,H,Q,A,G),0<Q,Q<=H,H<=C,C<=B,B<=RAW,
             0<A,A<=G,G<=X,X<=B,Q<=A,X+C<=B+H,
             z.If(Q==H,G==X,z.And(G<=A+1,G<X)),
             z.Implies(B==C,z.And(A==Q,G==Q)))
    prove("15 post-fill cut only on a previously cut side",base,z.And(
          C<=post,post<=B,post>0,z.Implies(post!=C,B!=C),(G==X)==(Q==H)))

    # The generated selectors at 558/559 and 598/599 may select the
    # other side when the loser becomes flat. Both have the same OI
    # but need not have the same basis or the same cushion.
    other = z.Int("other_basis")
    for long in (True,False):
        left,right = (post,other) if long else (other,post)
        for i in range(2):
            y = A if i==int(not long) else X-G
            m = 40*i
            at = 2788+144*i
            p = Fragment(lines[at:at+32],{542+5*i:y if long else ZERO,
                         543+5*i:ZERO if long else y,392:C,412:C,394:left,414:right,
                         "read_0":ZERO,"read_3":ZERO})
            decoded = p[559+m]
            prove("15 selected post basis "+str((long,i)),
                  z.And(base,C<=other,other<=RAW),z.And(ok(p),p[558+m]==C,
                  C<=decoded,decoded<=RAW,y<=decoded,
                  z.Implies(y>0,decoded==post),
                  z.Implies(z.And(y>0,p[560+m]==0),B>C)))

    # Exact, variable-denominator contractsUp. Use the cross product
    # order, then only the integral implication v < u+1 => v <= u.
    before,after,y,D = z.Reals("old_up new_up row new_basis")
    upper = z.And(0<o,o<=b,x>=0,x<=b,0<=y,y<=D,o<=D,y*b<=x*D,
                  (before-1)*b<x*o,x*o<=before*b,(after-1)*D<y*o,y*o<=after*D)
    prove("15 both upper conversions under the changed denominator",upper,z.And(
          after<before+1,before<o+1,after<o+1,
          z.Implies(y==0,after<1)),"QF_NRA")


def delta_flags(lines):
    # The number sent to the final predicate comes from all 16
    # chronological visits. Start with the literal Call.asked.length=1,
    # allowing nonzero bytes at any disabled index.
    n = z.Int("passed")
    asks = z.IntVector("request",16)
    active = [z.And(i<n,q!=0) for i,q in enumerate(asks)]
    hits = z.Sum(*(z.If(a,1,0) for a in active))
    dom = z.And(0<=n,n<=16,words(*asks),hits==1)
    flags = z.Sum(*(z.If(i<n,UNIT,0) for i in range(16)))
    prove("15 filtered singleton determines scan length",dom,z.And(n>=1,flags==n*UNIT))
    # The priced prefix theorem supplies the scan flag word. The only
    # writer in a nonzero fill is the actual generated increment.
    old = z.Int("old_flags")
    f = Fragment(lines[3517:3523],{"st_flags":old})
    prove("15 singleton increment in bounds",z.And(old>=0,old<=16*UNIT),
          z.And(ok(f),f[757]==old+1))
    cursor = n*UNIT
    prior = []
    for a in active:
        prior.append(z.Implies(a,cursor==n*UNIT))
        cursor = z.If(a,cursor+1,cursor)
    prove("15 no earlier debit and one terminal low digit",dom,z.And(
          *prior,cursor==n*UNIT+1))


def delta(lines):
    delta_headers()
    delta_split(lines)
    delta_flags(lines)


def verify(tag,t,source):
    require(tag==15 and t.group_size==16 and t.typed and not t.calls and
            sha256(source.encode()).hexdigest()==PINS[15][1],"15 economic source binding")
    shape(tag,source)
    e = Guards(t,source)
    # Use the identical names and scalar semantics of the companion
    # proofs. Error numbers have no effect on the successful direction.
    lines = [re.sub(r" else \d+$"," else 34",s).replace("step_","").replace("fn2_calc","calc")
             for s in e.raw]
    records = fixed(e)
    clocks_and_inputs(e)
    bound = e.all()
    # Keep these proofs executable here. No prior JSON verdict, assumed
    # success bit, guard hypothesis or example fixture is consumed.
    conversion()
    delta(lines)
    path.rounding()
    for lemma in (scan,path.checked_quotients,divisions,path.front,request,
                  path.split.rates,path.split.movement,path.held_and_fee,
                  path.side,path.values,path.margins,path.settlement,
                  path.trading,carry,path.finish):
        lemma(lines)
    return dict(selector=tag,targets=["TakeoverText.Works"],source_sha256=PINS[tag][1],
                scope=__doc__,fixed_sites=records,economic=bound,
                dependencies=["ordered lookup and free position selection",
                              "Sane and VaultCovers projections on the same decoded records",
                              "hand composition of widened division and margin cuts"],
                formal_equivalence=False)
