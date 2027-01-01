"""TradeText.PremiumMoves for a successful fill of Core 11 or 23.

Project the generated scalar blocks and three market stores. Start from
the two converted closing capacities, the actual quantity and price of
the fill, and the two post-fill open interests. Assume the decoded offer
and matcher response, correct traversal, settlement and the stated numeric
bounds. The division and product cuts below are local. Neither full trade
admission nor the computation of the complete premium sum is proved here.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from rootbit_observations import observations
from source_offer import PINS, shape
from source_price import CENTER, WINDOW
from source_walk import layout
from source_walk_close import Fragment

TOP = 1500 * 100000000
LIMIT = TOP * WINDOW
MOD = MAX+1
SCALE = 1000000
MAX_OI = 10**13


class Scalar(Fragment):
    """Replace only exact arithmetic operands, saving their incoming values."""
    def __init__(self, lines, inputs, cuts=None):
        self.cuts = dict(cuts or {})
        self.at = {}
        super().__init__(lines,inputs)
        require(not self.cuts and not self.stale,"unexpected premium cut")

    def expr(self, text):
        if text in self.cuts:
            self.at[text] = self.env.copy()
            return self.cuts.pop(text)
        return super().expr(text)


class Fill:
    """Normalize the matcher callback's register allocation to that of 11."""
    def __init__(self, tag, source):
        shape(tag,source)
        self.tag = tag
        self.lines = [s.strip() for s in source.splitlines()]
        prefix = "account trade_books remaining group 16 market owned "
        header, = [s for s in self.lines if s.startswith(prefix)]
        size,fields = layout(header,prefix)
        require(size == 472,"market size")
        for n,field,offset in ((2,"rawBasisLong",336),(5,"rawBasisShort",344),
                (12,"premiumEwma",296),(13,"markPrice",280),(18,"tradeFeeBps",232),
                (20,"maxMoveBps",240),(21,"fundingCfg",272),(22,"lastOracleSlot",288),
                (23,"premiumSlot",440),(24,"fundingOwed",448)):
            require(fields[field]==(offset,8) and self.lines.count(
                f"let step_read_{n}:u64 = market.{field}")==1,"premium read "+field)
        for field,n in (("oiLong",233),("oiShort",253),("premiumEwma",416),
                        ("premiumSlot",417),("fundingOwed",418)):
            dest = "market."+field+" = "
            require([s for s in self.lines if s.startswith(dest)]==[dest+self.name(n)],
                    "premium store "+field)
        # Each generated loop copies the slot through a carry register.
        # Bind the unique clock read, carry and identity assignment in order.
        clock = "var st_slot:u64 = clock_slot()"
        carry = "let step_carry_slot:u64 = st_slot"
        again = "st_slot = step_carry_slot"
        require([s for s in self.lines if s.startswith(("var st_slot:", "st_slot = "))
                 or "step_carry_slot" in s]==[clock,carry,again] and
                self.lines.index(clock)<self.lines.index(carry)<
                self.lines.index("market.premiumSlot = "+self.name(417))<
                self.lines.index(again),"fill clock")

    def name(self, n):
        if self.tag==23:
            # The matcher uses one more local for the second capacity.
            n = {36:64,39:68,42:72}.get(n,n+29 if n>=44 else n)
        return "step_fn2_calc"+str(n)

    def rename(self, match):
        n = int(match[1])
        if self.tag==23:
            require(n<=14 or n in (64,68,72) or n>=73,"unexpected matcher input")
            n = {64:36,68:39,72:42}.get(n,n-29 if n>=73 else n)
        return "calc"+str(n)

    def block(self, start, stop):
        def boundary(s):
            if isinstance(s,int):
                return "var "+self.name(s)+":u64 = 0"
            return s
        first = self.lines.index(boundary(start))
        last = self.lines.index(boundary(stop),first+1)
        return [re.sub(r"\bstep_fn2_calc(\d+)\b",self.rename,line)
                .replace("step_read_","r").replace("quote_size","leg_qty")
                .replace("quote_price","leg_price") for line in self.lines[first:last]]


def inputs(fill):
    left,right,qty,price,mark,opened_a,opened_b = z.Ints("a b qty price mark post_long post_short")
    slot = fill.block(36,39)
    p = Scalar(slot+fill.block(44,54)+fill.block(258,
               "let "+fill.name(259)+":u128 = (u128("+fill.name(258)+
               ") * u128(step_read_13) + u128(1000000 - 1)) / u128(1000000)")+fill.block(313,350),
               {"leg_qty":qty,"leg_price":price,"r13":mark,39:left,42:right,
                233:opened_a,253:opened_b})
    both = least(qty,least(left,right))
    hand = least(qty-both,z.If(left>=right,left,right)-both)
    new = qty-both-hand
    dom = words(left,right,qty,price,mark,opened_a,opened_b)
    prove("PremiumMoves fill inputs",dom,z.And(p.ok,
          p[36]==z.If(price==0,mark,price),p[47]==both,p[52]==hand,
          p[53]==new,p[313]==hand+new,p[313]==qty-both,
          p[258]==z.If(opened_a>=opened_b,opened_a,opened_b)))


def decay(fill):
    premium,since,slot,cfg,move,fee = z.Ints("premium since slot cfg move fee")
    speed,whole,product = z.Ints("decay_speed whole elapsed_loss")
    first = "let step_fn2_calc5:u64 = step_read_21 / 4294967296"
    mult = f"u64((u128(calc13) * u128(calc277)) % {MOD})"
    p = Scalar(fill.block(first,15)+fill.block(268,289),
               {"r12":premium,"r20":move,"r21":cfg,"r18":fee,"r23":since,"st_slot":slot},
               {"calc9 / calc10":speed, "calc274 / calc13":whole, mult:product%MOD})
    top = least((cfg/2**32)%65536,move)*100000000
    fade = cfg/2**48
    magnitude = z.If(premium>=CENTER,premium-CENTER,CENTER-premium)
    dt = z.If(slot>=since,slot-since,0)
    # The floor quotient decides whether the premium has faded to zero
    # before the product is used. A product in the live branch fits a word.
    dom = z.And(words(premium,since,slot,cfg,move,fee,speed,whole),move<=1500,
                speed<=top,magnitude<=top,product>=0,
                z.If(z.Or(fade==0,speed==0),product==0,(whole<dt)==(product>magnitude)))
    residual = z.If(product>=magnitude,0,magnitude-product)
    prove("PremiumMoves top, fee and starting rate",dom,z.And(
        p.ok,p[9]==top,p[10]==fade,p[13]==z.If(fade==0,0,speed),
        (p[14]==1)==(fee>0),p[14]<=1,(p[268]==1)==(premium>=CENTER),
        p[274]==magnitude,p[277]==dt,p[287]==CENTER+z.If(premium>=CENTER,residual,-residual)))


def slot_window(fill):
    since,last,slot = z.Ints("since last slot")
    p = Scalar(fill.block(361,379),{"r23":since,"r22":last,"st_slot":slot})
    end = last+least(z.If(slot>=last,slot-last,0),WINDOW)
    start = z.If(last>=since,last,since)
    prove("PremiumMoves old premium interval",words(since,last,slot),z.And(
        p.ok,p[361]==start-since,p[367]==end,p[373]==z.If(start<=end,end-start,0),p[373]<=WINDOW))


def progression(fill):
    # The same descending progression used by Op 4. The floor quotient
    # determines whether any old premium remains when the interval starts.
    speed,skip,span,amplitude,whole,elapsed,count = z.Ints(
        "speed skipped span amplitude whole elapsed_loss horizon")
    mult = f"u64((u128(calc13) * u128(calc361)) % {MOD})"
    rect = f"u64((u128(calc379) * u128(calc385)) % {MOD})"
    step = f"u64((u128(calc13) * u128(calc385)) % {MOD})"
    disc = f"u64((u128(calc387) * u128(calc388)) % {MOD})"
    box,scaled,discount = z.Ints("rectangle speed_count twice_discount")
    p = Scalar(fill.block(379,394),{13:speed,361:skip,373:span,274:amplitude,
               278:z.If(speed==0,1,0)},
               {"calc274 / calc13":whole,mult:elapsed%MOD,"calc381 / calc13":count,
                rect:box,step:scaled,disc:discount})
    dom = z.And(words(speed,skip,span,amplitude,whole,count,box,scaled,discount),
                speed<=TOP,amplitude<=TOP,span<=WINDOW,elapsed>=0,
                z.If(speed==0,elapsed==0,(whole<skip)==(elapsed>amplitude)))
    initial = z.If(elapsed>amplitude,0,amplitude-elapsed)
    used = z.If(speed==0,span,least(count,span))
    prove("PremiumMoves elapsed fade and positive slots",dom,z.And(
        p[379]==initial,p[379]<=amplitude,p[385]==used,p[385]<=span,
        z.Implies(speed!=0,p.at["calc381 / calc13"]["calc381"]==initial+speed-1),
        p.at[disc]["calc387"]==scaled,p.at[disc]["calc388"]==z.If(used==0,MAX,used-1)))
    # A positive slot n has speed*(n-1) <= initial. Thus twice the
    # triangular discount is at most initial*n and is even. This uses
    # the same product cuts as the price progression, including n=0.
    bounds = z.And(dom,box<=LIMIT,scaled<=LIMIT,discount<=box,discount%2==0,
                   z.Implies(used==0,z.And(scaled==0,box==0)))
    prove("PremiumMoves carried premium-slots",bounds,z.And(
        p.ok,2*p[391]==2*box-discount,p[391]<=box,p[391]<=LIMIT))


def branch(fill, fee, moved, prior, slot, since, rate, long_raw, short_raw, area, debt):
    # Join the fee and quantity flags to the three actual market writes.
    p = Scalar(fill.block(351,361)+fill.block(394,398)+fill.block(415,420),
               {14:z.If(fee!=0,1,0),313:moved,350:rate,391:area,
                268:z.If(prior>=CENTER,1,0),"r2":long_raw,"r5":short_raw,
                "r12":prior,"r23":since,"r24":debt,"st_slot":slot})
    active = z.And(fee!=0,moved!=0)
    domain = z.And(words(fee,moved,prior,slot,since,rate,long_raw,short_raw,area,debt),
                   area<=LIMIT,debt>=CENTER-2*LIMIT,debt<=CENTER+2*LIMIT)
    owed = z.If(z.And(long_raw==0,short_raw==0),CENTER,
                debt+z.If(prior>=CENTER,area,-area))
    prove("PremiumMoves flag multiplication",domain,z.And(*p.flags))
    prove("PremiumMoves three stored words",domain,z.And(p.ok,
          p[416]==z.If(active,rate,prior),p[417]==z.If(active,slot,since),
          p[418]==z.If(active,owed,debt)))
    return p,domain


def accrued_limit(project,fill):
    """Preserve the time-dependent limit, including an unchanged stamp."""
    since,last,slot = z.Ints("since last slot")
    delta = Scalar(fill.block(361,379),{"r23":since,"r22":last,"st_slot":slot})
    def clipped(t):
        return least(z.If(t>=last,t-last,0),WINDOW)
    start,stop = clipped(since),clipped(slot)
    ordered = z.And(words(since,last,slot),since<=slot)
    prove("Limits incremental premium slots",ordered,z.And(delta.ok,
          0<=start,start<=stop,stop<=WINDOW,delta[373]==stop-start))
    # In progression(), the rectangle has amplitude left after skip
    # times min(positive terms, delta). The discount is nonnegative.
    # All cuts here are real relaxations of the same unsigned products.
    top,base,span,amp,terms,box,area = z.Reals(
        "top start span amplitude used rectangle charged_area")
    bound = top*(WINDOW+base)
    ext = top*span
    data = z.And(0<=top,top<=TOP,0<=base,0<=span,base+span<=WINDOW,
                 0<=amp,amp<=top,0<=terms,terms<=span,box==amp*terms,0<=area,area<=box)
    prove("Limits exact premium projection",data,z.And(
          0<=bound,box<=ext,area<=ext,0<=ext,ext<=LIMIT,
          bound+ext==top*(WINDOW+base+span),bound+ext<=2*LIMIT),"QF_NRA")

    fee,moved,prior,rate,l,s,bill,debt,before,extra = z.Ints(
        "fee moved prior rate raw_long raw_short area debt limit_before extension")
    p,domain = branch(fill,fee,moved,prior,slot,since,rate,l,s,bill,debt)
    active = z.And(fee!=0,moved!=0)
    projected = z.And(ordered,words(fee,moved,prior,rate,l,s,bill,debt,before,extra),
                      before+extra<=2*LIMIT,extra<=LIMIT,bill<=extra,
                      CENTER-before<=debt,debt<=CENTER+before)
    # The first equation identifies which window the new allowance
    # belongs to even when the last oracle slot is ahead of this slot.
    after = z.If(active,before+extra,before)
    prove("Limits stamp and funding debt "+str(fill.tag),projected,z.And(
        domain,p.ok,p[417]<=slot,clipped(p[417])==z.If(active,stop,start),
        after<=2*LIMIT,CENTER-after<=p[418],p[418]<=CENTER+after))
    return observations(project,"premium_bound",3,
        {"balances.key":z.IntVal(0),"fee":fee,"moved":moved,"old_rate":prior,
         "area":bill,"extension":extra,"raw_long":l,"raw_short":s,
         "balances.owed":debt,"balances.bound":before},
        {"balances.owed":p[418],"balances.bound":after},None,projected,
        "Positions.Limits fundingOwed and premiumSlot "+str(fill.tag))


def weight_bounds():
    gap,part = z.Reals("gap part")
    prove("PremiumMoves weighted product fits the actual word",z.And(
        gap>=0,gap<=2*TOP,part>=0,part<=250000),
        z.And(0<=gap*part,gap*part<=gap*250000,gap*part<=MAX),"QF_NRA")


def movement(fill):
    effective,mark,top,fee,moved,oi,old = z.Ints("effective mark top fee moved oi faded")
    relative,share,product = z.Ints("relative share weighted")
    up = f"u64((u128(calc340) * u128(calc334)) % {MOD})"
    down = f"u64((u128(calc344) * u128(calc334)) % {MOD})"
    own_cut, weight_cut = "calc322 / r13","calc331 / calc258"
    p = Scalar(fill.block(350,351),
               {9:top,14:z.If(fee!=0,1,0),36:effective,258:oi,
                287:old,313:moved,"r13":mark,"r18":fee},
               {own_cut:relative,weight_cut:share,up:product,down:product})
    # Price 0 is replaced by the mark. Its distance and own premium vanish.
    # For each product cut, prove both the input operands and the bounds.
    base = z.And(words(effective,mark,top,fee,moved,oi,old,relative,share,product),
                 mark>0,mark<=10**12,effective>0,effective<=10**12,top<=TOP,
                 moved<=MAX_OI,CENTER-top<=old,old<=CENTER+top,
                 z.Implies(effective==mark,relative==0))
    premium_distance = least(relative,top/SCALE)*SCALE
    own = CENTER+z.If(mark<=effective,premium_distance,-premium_distance)
    gap = z.If(own>=old,own-old,old-own)
    part = z.If(oi==0,0,least(share,250000))
    far = z.If(mark<=effective,effective-mark,mark-effective)
    prove("PremiumMoves relative price, post-fill weight and 1/4 cap",z.And(base,moved>0),
          z.And(p.at[own_cut]["calc322"]==far*SCALE,p[330]==own,
                p.at[weight_cut]["calc331"]==moved*SCALE,p[334]==part,
                part<=250000,gap<=2*TOP))
    active = z.And(fee>0,moved>0)
    prove("PremiumMoves weighted gap operands",z.And(base,active),z.And(
        z.Implies(own>=old,p.at[up]["calc340"]==gap),
        z.Implies(own<old,p.at[down]["calc344"]==gap)))
    # The incoming product is |own - old| times the part. Any value within
    # its bound suffices to check truncation toward zero and both additions.
    dom = z.And(base,product<=gap*250000,z.Implies(part==0,product==0))
    step = product/SCALE
    updated = old+z.If(own>=old,step,-step)
    prove("PremiumMoves signed interpolation and no movement",dom,z.And(
        p.ok,p[350]==z.If(active,updated,old),p[350]>=CENTER-top,p[350]<=CENTER+top))
    return dom,fee,moved,old,own,product,p[350]


def check(project,tag,source):
    fill = Fill(tag,source)
    inputs(fill)
    decay(fill)
    slot_window(fill)
    progression(fill)
    dom,fee,moved,old,own,product,rate = movement(fill)
    prior,slot,since,key = z.Ints("prior slot since market_key")
    long_raw,short_raw,area,debt = z.Ints("rawLong rawShort area old_debt")
    now = z.And(key>=0,key<2**256)
    label = "TradeText.PremiumMoves "+str(tag)
    # Compose the actual interpolation with the final branch. Use independent
    # debt inputs in the second check so every permitted slot sum is covered.
    step,domain = branch(fill,fee,moved,prior,slot,since,z.Int("new_rate"),
                         long_raw,short_raw,area,debt)
    before = {"balances.key":key,"fee":fee,"moved":moved}
    debt_proof = observations(project,"premium_debt",2,
        {**before,"balances.owed":debt,"old_rate":prior,"raw_long":long_raw,
         "raw_short":short_raw,"area":area},
        {"balances.owed":step[418]},None,z.And(now,domain),label+" old interval")
    premium = z.substitute(step[416], (z.Int("new_rate"),rate))
    fill_proof = observations(project,"premium_fill",2,
        {**before,"balances.premium":prior,"balances.since":since,"slot":slot,
         "faded":old,"target":own,"weighted":product,"shift":product/SCALE},
        {"balances.premium":premium,"balances.since":step[417]},None,
        z.And(now,dom,words(slot,since),prior>=CENTER-TOP,prior<=CENTER+TOP),label+" premium")
    return [fill_proof,debt_proof,accrued_limit(project,fill)]


def verify(project):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,
            "premium project binding")
    weight_bounds()
    selectors = {}
    for tag in (11,23):
        module,reviewed = PINS[tag]
        key = str(tag)
        row = rows[key]
        raw = (project/(module.lower()+".root")).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and not row["linked_only"] and tag in build["generated"]
                and row["output"]==module.lower()+".root" and row["entry"]==module+".entry"
                and digest==reviewed==row["source_sha256"]==build["bindings"][key]["source"],
                "premium source binding "+key)
        contracts = check(project,tag,raw.decode("ascii"))
        selectors[key] = dict(source_sha256=digest,contracts=contracts)
    return dict(scope=__doc__,selectors=selectors,target="TradeText.PremiumMoves",
                assumptions=["Converted capacities and resulting open interests from the fill",
                             "MAX_PRICE, post-fill open interest, nonzero mark and incoming Positions.Limits",
                             "Exact relative price, share, decay and weighted gap at arithmetic cuts",
                             "Exact rectangle, fade and triangular discount at the progression cuts",
                             "Correct ordered visits and preserved markets on matcher return"],
                formal_equivalence=False)
