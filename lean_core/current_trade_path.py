"""TradingWorks, ReducingAtTheMarkWorks and AnsweredTradesWork, economic path.

One pair of prefixes carries both portfolios from the other-market scan and
the ordered positive fills to the actual checked finish. Use Sane, VaultCovers,
Fresh and Ready on distinct markets and portfolios, the priced and margin
implications of Affords and the CanTrade budget. Two reductions at the mark
use only the vault bound and Ready. No successful finish, sufficient credit,
per-side pot allowance or successful collection of the debts is assumed.

These are compositional implications at the decoded scalar boundaries. Assume
the call and account setup, exact traversal, distinct places and row selection,
the returned matcher fills for 23, the preceding position conversions, index
resultOf operands in booking order, and the rounded cost and margin operands.
Use the post-fill unit and market identities, exact floor and ceiling cuts,
full retirements, uncut conversions, the generated cached margin equations
and the Sane margin limits. This does not prove every earlier
guard, wire or CPI semantics, compilation, or a history theorem.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_affords import fragment
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_equity import handoff, sums
from current_market_limits import occurrence
from current_trading import chunk, common, observe
from source_offer import PINS, shape


def bit(cond):
    return z.If(cond,1,0)


def positive(x):
    return z.If(x>0,x,0)


def packed(t,m,a,b):
    return t + 65536*m + 2**32*a + 2**33*b


def floors():
    # Real inequalities also hold at all integer floor quotients. A strict
    # gap of < 1 between two integers gives the non-strict monotonicity.
    x,y,h,d,q,r,s,n = z.Reals("x y part owed q r s larger")
    prove("Trade share high word and pooled credit",z.And(words(x,y,h,d,q,r),
        d>=1,x+y<=d,h<=d,q*d<=x*h,r*d<=y*h),
        z.And(x*h<(MAX+1)*d,x*h<2**128,q<=x,q+r<=h),"QF_NRA")
    prove("Trade share monotone",z.And(d>=1,x>=0,h>=0,h<=n,
        q*d<=x*h,x*n<(s+1)*d),q<s+1,"QF_NRA")
    amount,bps = z.Reals("amount bps")
    prove("Trade lending cap and band fit",z.And(words(amount,bps),bps<=10000),
          z.And(amount*bps<2**128,amount*bps<=MAX*10000),"QF_NRA")


def funds(pool,cross,lent,limit):
    return pool+least(cross,positive(limit-lent))


def pots(code,base,rate,pool,cross,lent,result,label):
    # maxFrontBps <= BPS, the input to this division is unchanged by
    # moving funds between crossMarginBuffer and crossMarginLent.
    x,y,l,k = z.Ints("pool cross lent cap")
    code = occurrence(code,f"u128(calc{base}) * u128(calc{rate}) / u128(10000)","u128(cap)")
    p = fragment(code,{pool:x,cross:y,lent:l,"cap":k})
    amount = funds(x,y,l,k)
    prove(label, z.And(words(x,y,l,k),x+y<=MAX),z.And(
        p.ok,p[base]==least(MAX,y+l),p[result]==amount,amount<=x+y,amount<=x+MAX-l))


def share(tag,lines,scan):
    alt = tag==23
    offset = 29*alt
    first = 604+58*alt
    last = 2676+545*alt
    amount,due,off,g,h,hi,hj,q,r,qty,a,b = z.Ints(
        "funds owed inactive left right high_l high_r q_l q_r requested credit_t credit_m")
    if scan:
        pots(lines[first+3:first+44],163,156,"read_9","read_10","read_12",171,
             f"Trade {tag} other funds")
        code = lines[first+44:first+103]
        env = {158:off,171:amount,"read_11":due,"read_23":g,"read_30":h}
        den,num,out = "read_11",("read_23","read_30"),183
    else:
        pots(lines[last:last+41],516+60*alt,1,205+offset,202+offset,206+offset,
             524+60*alt,f"Trade {tag} funds after payout")
        code = lines[last+41:last+96]
        gains = (545,561) if alt else (213,214)
        env = {195+offset:off,524+60*alt:amount,203+offset:due,gains[0]:g,gains[1]:h}
        den,num,out = f"calc{203+offset}",tuple("calc"+str(i) for i in gains),535+60*alt
    for i,(high,quot) in enumerate(((hi,q),(hj,r))):
        prod = f"u128({num[i]}) * u128(calc{out+8*i-6})"
        code = occurrence(code,f"u64({prod} / 18446744073709551616)",f"high{i}")
        code = occurrence(code,f"{prod} / u128({den})",f"u128(share{i})")
        env.update({f"high{i}":high,f"share{i}":quot})
    p = fragment(code,env)
    live = z.And(off==0,due!=0)
    base = z.And(words(*env.values()),off<=(255 if scan else 1),g+h<=due,
                 z.Implies(due>0,z.And(hi<due,hj<due,q<=g,r<=h,q+r<=least(amount,due))))
    label = f"Trade {tag} "+("other" if scan else "post-payment")
    bound = z.And(p.ok,p[out]==z.If(live,q,0),p[out+8]==z.If(live,r,0),
        p[out]+p[out+8]<=amount, p[out]<=g,p[out+8]<=h,
        *(z.Implies(live,p[out+8*i-6]==least(amount,due)) for i in (0,1)))
    prove(label+" shares",base,bound)
    if not scan:
        return
    # Even when the row is absent, both credited inputs are the loaded
    # gain fields (zero for an absent position). A traded market is skipped.
    j = 273+222*alt
    code = lines[j:j+3]+lines[first+103:first+113]
    step = fragment(code,{"arg0":qty,"arg3":a,"arg4":b,183:p[183],191:p[191]})
    prior = z.And(base,words(a,b,qty),a+b+amount<=MAX)
    prove(label+" paired carry",prior,z.And(step.ok,
          step[194]==a+z.If(qty==0,p[183],0),step[195]==b+z.If(qty==0,p[191],0),
          step[194]+step[195]<=a+b+amount))


def scan_flags(tag,lines,second):
    alt = tag==23
    marker,status,pad,rate = z.Ints("marker status pad rate")
    packed_market = marker+status*2**32+pad*2**40+rate*2**48
    t = 195+222*alt
    f = 604+58*alt
    n = 48*alt
    clock,last,age,price,qty,x,y,a,b,left,right = z.Ints(
        "clock last age price qty long_t short_t long_m short_m stale_t stale_m")
    args = {"read_17":packed_market,"read_13":price,"read_18":last,"read_19":age,
            "arg0":qty,"arg1":clock,"arg2":packed(0,0,left,right),
            "fn0_calc5":x,"fn0_calc8":y,"fn1_calc5":a,"fn1_calc8":b}
    base = z.And(words(marker,status,pad,rate,*args.values(),left,right),marker<2**32,
                 status<256,pad<256,rate<=10000,left<=1,right<=1)
    packed_fields = ("u64(market.marker) + u64(market.status) * 4294967296 + "
                     "u64(market.pad) * 1099511627776 + u64(market.maxFrontBps) * 281474976710656")
    for prefix in ("","step_"):
        require(f"let {prefix}read_17:u64 = "+packed_fields in second,"same packed market")
    head = second.index("let calc1:u64 = step_read_17 / 281474976710656")
    # Bind the generated quotient expressions to an arbitrary input word.
    word = z.Int("input_header")
    status_row = fragment(second[head:head+7],{"step_read_17":word})
    hdr = fragment(lines[t:t+2]+lines[f:f+3],{"read_17":word})
    byte = (word / 2**32) % 256
    fee = word / 2**48
    prove(f"Trade {tag} both generated header reads",words(word),z.And(
          status_row.ok,hdr.ok,*hdr.flags,status_row[1]==fee,status_row[4]==bit(byte==0),
          hdr[2+n]==byte,hdr[156]==fee,hdr[158]==byte))
    # Exhibit the quotient and the remainder for each extraction.
    high = status+pad*256+rate*65536
    low = marker+status*2**32+pad*2**40
    for dividend,quotient,remainder,divisor in (
            (packed_market,high,marker,2**32),(high,pad+rate*256,status,256),
            (packed_market,rate,low,2**48)):
        prove(f"Trade {tag} header decomposition {divisor}",base,z.And(
              dividend==quotient*divisor+remainder,0<=remainder,remainder<divisor,
              words(dividend,quotient)))
        d,q,r = z.Ints("d q r")
        prove(f"Trade {tag} unique header digits {divisor}",
              z.And(q>=0,r>=0,r<divisor,d==q*divisor+r),
              z.And(d/divisor==q,d%divisor==r))
    old = z.And(status==0,z.Or(price==0,clock>last+age))
    def stale(prev,units):
        return bit(z.Or(prev!=0,z.And(old,units+qty!=0)))
    age_test = fragment(lines[t+2:t+38],{2+n:status,**args})
    prove(f"Trade {tag} active price",base,z.And(age_test.ok,*age_test.flags,
          age_test[12+n]==bit(old)))
    holds = fragment(lines[t+38:t+66],args)
    prove(f"Trade {tag} traded or held",base,z.And(holds.ok,*holds.flags,
          holds[24+n]==bit(x+y+qty!=0),holds[36+n]==bit(a+b+qty!=0)))
    from itertools import product
    for bits in product(range(2),repeat=5):
        prior_t,prior_m,expired,used_t,used_m = map(z.IntVal,bits)
        flags = fragment(lines[t+66:t+78],{
            12+n:expired,24+n:used_t,36+n:used_m,"arg2":packed(0,0,prior_t,prior_m)})
        lhs,rhs,e,h,k = bits
        expected = packed(0,0,int(lhs or (e and h)),int(rhs or (e and k)))
        require(z.is_true(z.simplify(z.And(flags.ok,*flags.flags,flags[54+n]==expected))),
                "stale update "+str((tag,bits)))
    after = (stale(left,x+y),stale(right,a+b))
    # Fits: a traded row in an old active market must be a full mutual
    # reduction. Hence both parties already have a position there.
    fits = z.Implies(z.And(old,qty!=0),z.And(x+y>0,a+b>0))
    for i,(prev,units) in enumerate(((left,x+y),(right,a+b))):
        priced = z.Implies(old,units==0)
        prove(f"Trade {tag} Priced {i}",z.And(base,fits,priced,prev==0),after[i]==0)
    for i,key in enumerate(("leg_qty","st_slot","st_counts","st_credT","st_credM")):
        require(f"let arg{i}:u64 = {key}" in lines,"scan operands")
    for key,num in (("counts",54+n),("credT",194),("credM",195)):
        require(f"var st_{key}:u64 = 0" in lines and f"st_{key} = calc{num}" in lines,
                "scan carry "+key)
    for i,name in enumerate(("bid","ask")):
        require(f"read_{23+7*i} = load64({name}, row{i} + 64)" in lines,"other gain")
    for i,field in enumerate(("realizedPool","insurance","totalPosPnl","insFronted"),9):
        require(f"let read_{i}:u64 = market.{field}" in lines and
                f"let step_read_{i-3}:u64 = market.{field}" in lines,"market "+field)


def booking(tag,shared,i):
    n = i*52
    owed,prior,other,lock,won,lost,x,y,l,k = z.Ints(
        "owed prior other lock won lost pool cross lent cap")
    held,gain = (("step_read_"+str(a+7*i) for a in (31,28)) if tag==11
                 else (55+7*i,52+7*i))
    inputs = {("step_read_8" if i==0 else 114):owed,gain:prior,held:lock,85+n:won,101+n:lost}
    p = fragment(chunk(shared,103+n,50)+chunk(shared,121+n,18),inputs)
    net = prior+least(won,MAX-owed)-lost
    loss = positive(-net)
    pending = positive(net)
    debt = positive(loss-lock)
    label = f"Trade {tag} booking {i}"
    sane = z.And(words(*inputs.values(),other),prior+other<=owed)
    prove(label+" Ready debt and next owed",sane,z.And(
        p.ok,p[110+n]==loss,p[112+n]==loss-debt,p[123+n]==debt,
        p[121+n]==lock-loss+debt,p[122+n]==pending,
        p[114+n]==owed-prior+pending,p[114+n]>=other+pending))
    # The balance of the loss is also collected. Payment happens only
    # after both parties have paid both the lock part and the free part.
    keys = ("step_read_6","step_read_7","step_read_9") if i==0 else (128,126,129)
    used,d = z.Ints("used debt")
    env = {**dict(zip(keys,(x,y,l),strict=True)),112+n:used,123+n:d}
    collect = fragment(chunk(shared,116+n,22)+chunk(shared,125+n,22),env)
    pool,cross,lent = [collect[a+n] for a in (128,126,129)]
    prove(label+" two receipts and invariant lending base",
          z.And(words(*env.values(),k),x+y+used+d<=MAX),z.And(
              collect.ok,pool+cross==x+y+used+d,cross+lent==y+l,
              pool>=x,cross>=y,lent<=l,
              funds(x,y,l,k)<=funds(pool,cross,lent,k)))
    money,mm = z.Ints("money mm")
    q = fragment(chunk(shared,455+40*i,18),{held:lock,211+i:money,443+40*i:mm})
    kept,release = q[457+40*i],q[458+40*i]
    prove(label+" cash partition",words(lock,money,mm),z.And(
        q.ok,kept<=mm,kept+release==money,words(kept,release)))


def joint_payment(project,tag,shared):
    start = shared.index(f"require calc122 <= {MAX} - calc174 else 34")
    pots(shared[start+2:start+43],186,1,180,178,181,194,f"Trade {tag} funds for joint payment")
    a,b,x,y,owed,available,active,pool,cross,lent = z.Ints(
        "left_gain right_gain left_rem right_rem owed funds active pool cross lent")
    env = {122:a,174:b,121:x,173:y,166:owed,194:available,4:active,180:pool,178:cross,181:lent}
    p = fragment(shared[start:start+2]+chunk(shared,195,80),env)
    valid = z.And(words(*env.values()),a+b<=owed,active<=1,available<=pool+cross,
                  available<=pool+MAX-lent,x+y+pool+cross<=MAX)
    paid = z.And(active==1,owed<=available)
    r,s = z.If(paid,a,0),z.If(paid,b,0)
    result = z.And(p.ok,p[195]==1-active,p[211]==x+r,p[212]==y+s,
        p[213]==a-r,p[214]==b-s,p[203]==owed-r-s,p[213]+p[214]<=p[203],
        p[202]+p[205]==pool+cross-r-s,p[202]+p[206]==cross+lent,
        z.Implies(z.Not(paid),z.And(p[205]==pool,p[202]==cross,p[206]==lent)))
    label = f"Trade {tag} gains from the same pots"
    prove(label,valid,result)
    # Unpaid: the denominator is still the amount owed after both
    # bookings and funds can only have grown. Paid: both shares are zero.
    pre,post,e,f,c,d = z.Ints("pre_funds post_funds estimate_a estimate_b credit_a credit_b")
    domain = z.And(valid,words(pre,post,e,f,c,d),pre<=available,post<=p[202]+p[205],
        z.Implies(z.Not(paid),post==available),e<=a,f<=b,c<=p[213],d<=p[214],c+d<=post,
        z.Implies(z.And(owed==p[203],pre<=post,a==p[213],b==p[214]),z.And(e<=c,f<=d)))
    prove(label+" before and after shares",domain,z.And(
        e<=p[211]-x+c,f<=p[212]-y+d,p[211]-x+p[212]-y+c+d<=pool+cross))
    for field,k in (("realizedPool",205),("insurance",202),("insFronted",206),("totalPosPnl",203)):
        require(f"market.{field} = calc{k}" in shared,"joint store "+field)
    return observe(project,"trade_path_credit",3,
        dict(credit_t=c,credit_m=d,estimate_t=e,estimate_m=f,paid_t=r,paid_m=s),
        dict(pots=pool+cross,available_t=x,available_m=y),
        dict(pots=p[202]+p[205],available_t=p[211]+c,available_m=p[212]+d),domain,label)


def split_price(tag,shared):
    qty,short,long,price,mark,room = z.Ints("qty short long price mark band")
    p = fragment(chunk(shared,44,50)+chunk(shared,215,32)+chunk(shared,237,24)
                 +chunk(shared,297,12)+chunk(shared,303,12),
                 {39:short,42:long,"quantity":qty})
    closed = least(qty,least(short,long))
    hand = least(qty-closed,z.If(short>long,short,long)-closed)
    add = qty-closed-hand
    domain = z.And(words(qty,short,long),qty>0)
    prove(f"Trade {tag} same adds for flags and fees",domain,z.And(
        p.ok,p[47]==closed,p[53]==add,p[52]==hand,
        p[220]==add+z.If(closed<long,hand,0),p[240]==add+z.If(closed<long,0,hand),
        p[298]==p[220],p[304]==p[240],
        z.Implies(closed==qty,z.And(p[220]==0,p[240]==0))))
    # Room is the exact floor of mark*(imBps-mmBps)/10000.
    require("let calc56:u128 = u128(step_read_13) * u128(calc55) / u128(10000)" in shared,
            "band rate")
    wire = "leg_price" if tag==11 else "quote_price"
    f = fragment(chunk(shared,36,6)+chunk(shared,58,48),
        {wire:price,"step_read_13":mark,57:room,"quantity":qty,47:closed})
    far = z.If(mark<=price,price-mark,mark-price)
    outside = z.And(price!=0,room<far)
    fits = z.And(domain,words(price,mark,room),mark!=0,z.Or(closed==qty,z.Not(outside)))
    prove(f"Trade {tag} Fits and Outside",fits,z.And(f.ok,
        f[65]==bit(z.Not(outside)),f[58]==bit(z.Or(price==0,mark<=price))))


def flags(tag,shared,lines):
    up,diff,bf,sf,reward,nb,ns,band = z.Ints("up diff bf sf reward adds_b adds_s in_band")
    inputs = {58:up,294:diff,302:bf,308:sf,"step_read_11":reward}
    end = shared.index("var calc313:u64 = 0")
    p = fragment(chunk(shared,295,12)+shared[end-8:end],inputs)
    domain = z.And(words(*inputs.values(),nb,ns,band),band<=1,up<=1,
                   diff+bf+sf+reward<=MAX,z.Implies(nb==0,bf==0),z.Implies(ns==0,sf==0))
    alt = tag==23
    off = 29*alt
    env = {key+off:value for key,value in ((220,nb),(240,ns),(65,band),(295,p[295]),
                                           (296,p[296]),(309,p[309]),(310,p[310]))}
    q = fragment(chunk(lines,499+off,36 if alt else 28),env)
    change = z.If(up==1,diff,-diff)
    eb,es = q[534 if alt else 504],q[541 if alt else 511]
    want_b = z.Or(nb>0,z.And(band==0,change+bf>0))
    want_s = z.Or(ns>0,z.And(band==0,sf-change>0))
    result = z.And(p.ok,q.ok,p[312]==reward+bf+sf,p[309]-p[296]==change+bf,
        p[310]-p[295]==sf-change,p[309]+p[296]==diff+bf,p[310]+p[295]==diff+sf,
        (eb>0)==want_b,(es>0)==want_s)
    prove(f"Trade {tag} NeedsInitial from actual charges",domain,result)
    if not alt:
        prove("Trade 11 mutual close at mark, arbitrary rewards",
            z.And(domain,nb==0,ns==0,diff==0,band==1),z.And(result,eb==0,es==0,
            *(p[k]==0 for k in (295,296,309,310))))
        return
    # Apply the same order to every operand of the two prefix updates.
    from current_answered import fill23
    m,buys,only,qty,price = z.Ints("market buys only qty price")
    row = fill23(m,buys,only,qty,price)
    choose = row["buys"]!=0
    code = chunk(lines,18,4)+chunk(lines,47,10)+lines[3097:3152]+lines[3170:3221]
    role_inputs = {k:z.Int("operand_"+str(k)) for k in
          (242,243,472,512,482,522,486,526,152,204,487,527,325,324,338,339,534,541)}
    roles = fragment(code,{"leg_buys":row["buys"],**role_inputs})
    results = []
    for left,right,source,opposite in ((545,561,242,243),(546,562,472,512),(547,563,482,522),
            (548,564,486,526),(549,565,152,204),(550,566,487,527),(551,567,325,324),
            (552,568,338,339),(556,571,534,541)):
        u,v = role_inputs[source],role_inputs[opposite]
        results.extend([roles[left]==z.If(choose,u,v),roles[right]==z.If(choose,v,u)])
    order = z.And(words(buys,only,qty,price,*role_inputs.values()),buys<256,only<256,
                  row["qty"]>0,row["price"]>0,role_inputs[534]<=1,role_inputs[541]<=1)
    prove("Trade 23 same matcher selection for both rows",order,z.And(
        roles.ok,*roles.flags,roles[48]==bit(choose),*results,
        row["buyer_only"]==bit(z.And(choose,only!=0)),
        row["seller_only"]==bit(z.And(z.Not(choose),only!=0))))


# Each prefix is for the SAME ordered list, with two entries per fill.
# The exposure columns are price-difference magnitude plus fees and
# the paying pots and rewards of that list, counted only once.
SIDE = ("here","loss","debt","kept","release","realized","credit","estimate",
        "paid","got","mm","im","upper_mm","upper_im","needs")
COLUMNS = ("count","pots","reward","exposure")+tuple(k+s for s in "TM" for k in SIDE)


def prefix(name):
    return {k:z.Int(name+"_"+k) for k in COLUMNS}


def side(row,s):
    return {k:row[k+s] for k in SIDE}


def invariant(row):
    a,b = [side(row,s) for s in "TM"]
    facts = [v>=0 for v in row.values()]
    for x in (a,b):
        facts.extend((
            x["loss"]>=x["debt"],x["loss"]<=x["here"]+x["debt"],
            x["kept"]+x["release"]+x["loss"]==x["here"]+x["debt"]+x["realized"],
            x["kept"]<=x["mm"], x["mm"]<=x["upper_mm"], x["im"]<=x["upper_im"],
            x["mm"]<=2**57*row["count"],x["im"]<=2**57*row["count"],
            x["estimate"]<=x["realized"]+x["credit"],x["needs"]<=row["count"],
            x["paid"]+x["got"]<=row["exposure"]))
    return z.And(*facts,a["credit"]+b["credit"]+a["realized"]+b["realized"]
                 <=row["pots"]+a["loss"]+b["loss"])


def prior():
    names = ("free","other","other_mm","other_im","other_credit","stale")
    return {k+s:z.Int(k+s) for k in names for s in "TM"} | {"other_pots":z.Int("other_pots")}


def ready(row,old,reduce):
    cash = sum(old["free"+s]+old["other"+s]+row["here"+s] for s in "TM")
    # The untouched pots use VaultCovers, never CanTrade's fee budget.
    valid = [words(*old.values()),row["count"]<=8,
             old["other_creditT"]+old["other_creditM"]<=old["other_pots"],
             cash+row["pots"]+row["reward"]+old["other_pots"]<=MAX]
    if reduce:
        valid.append(row["exposure"]==0)
    else:
        valid.append(cash+row["pots"]+row["reward"]+row["exposure"]<=MAX)
    for s in "TM":
        x = side(row,s)
        free,other,mm,im = [old[k+s] for k in ("free","other","other_mm","other_im")]
        valid.extend([x["debt"]<=free,old["stale"+s]<=1,other<=mm,z.Or(free==0,other==mm),
                      mm<=2**57*(8-row["count"]),im<=2**57*(8-row["count"])])
        if reduce:
            valid.append(x["needs"]==0)
    return z.And(*valid)


def capacity(row,old):
    limits = []
    # Ready for BOTH debt totals pays one actual pool balance. No
    # inequality charging a trader's gains only against its own loss.
    value = row["pots"]
    for s in "TM":
        x = side(row,s)
        free = old["free"+s]
        value += x["here"]+x["debt"]
        limits += [x["loss"]<=x["here"]+x["debt"],
                   words(x["debt"],x["release"],x["got"],x["paid"],
                         x["credit"]+old["other_credit"+s]),
                   free-x["debt"]+x["release"]+x["got"]+old["other"+s]+x["kept"]<=MAX,
                   old["other_mm"+s]+x["mm"]<=MAX,old["other_im"+s]+x["im"]<=MAX]
    return z.And(*limits,value<=MAX,row["exposure"]+row["reward"]<=MAX)


def induction():
    head,item = prefix("head"),prefix("item")
    full = {k:head[k]+item[k] for k in COLUMNS}
    prove("Trade paired empty prefix",z.BoolVal(True),invariant(dict.fromkeys(COLUMNS,0)))
    prove("Trade paired append",z.And(invariant(head),invariant(item),item["count"]==1),
          invariant(full))
    old = prior()
    for reduce in (True,False):
        label = "reductions" if reduce else "CanTrade"
        prove("Trade "+label+" on shared vault and both Ready",z.And(invariant(full),
              ready(full,old,reduce)),capacity(full,old))
        suffix = prefix("suffix")
        total = {k:full[k]+suffix[k] for k in COLUMNS}
        prove("Trade "+label+" any earlier fill",z.And(invariant(full),invariant(suffix),
              ready(total,old,reduce)),ready(full,old,reduce))
    # Available before paying gains is exactly the old pots plus both
    # losses. Nonnegative leftovers give guard room for the entire fill.
    x,y,p,a,b,d,e = z.Ints("lock_t lock_m pots loss_t loss_m debt_t debt_m")
    prove("Trade all receipt and payout widths",
        z.And(words(x,y,p,a,b,d,e),d==positive(a-x),e==positive(b-y),x+y+p+d+e<=MAX),
        z.And(p+a+b<=MAX,p+a+b+(x+d-a)+(y+e-b)<=MAX))


def single_fill():
    # Compose the booking, payment, share, price and margin results. The
    # assignment to T and M can be either of the two checked permutations.
    pool,reward,diff = z.Ints("pool reward difference")
    item = dict(count=1,pots=pool,reward=reward)
    facts = [words(pool,reward,diff)]
    payments = []
    fees = []
    for s in "TM":
        x = {k:z.Int("leg_"+k+s) for k in SIDE}
        free_after,fee = z.Ints("rem"+s+" fee"+s)
        r = x["realized"]
        facts.extend([words(*(v for k,v in x.items() if not k.startswith("upper_")),free_after,fee),
            x["debt"]==positive(x["loss"]-x["here"]),
            free_after==positive(x["here"]-x["loss"])+r,
            x["kept"]+x["release"]==free_after,x["kept"]<=x["mm"],
            x["mm"]<=x["upper_mm"],x["im"]<=x["upper_im"],
            x["mm"]<=2**57,x["im"]<=2**57,x["needs"]<=1,
            x["paid"]+x["got"]==diff+fee,x["estimate"]<=r+x["credit"]])
        item.update({k+s:v for k,v in x.items()})
        payments.append(r+x["credit"])
        fees.append(fee)
    item["exposure"] = diff+sum(fees)
    facts.append(sum(payments)<=pool+item["lossT"]+item["lossM"])
    prove("Trade joint effects form a one-fill prefix",z.And(*facts),invariant(item))


def carry(project,tag,lines):
    alt = tag==23
    start = 2772+545*alt
    codes = ((549,550,551,552,565,566,567,568,595,603) if alt else
             (123,458,296,309,175,498,295,310,535,543))
    out = [k+60*alt for k in (544,545,546,547,552,553,554,555,556,557,551)]
    head,item,old = prefix("pre"),prefix("item"),prior()
    full = {k:head[k]+item[k] for k in COLUMNS}
    need0,need1 = z.Ints("need_flag_t need_flag_m")
    env = {556:need0,571:need1} if alt else {504:need0,511:need1}
    domain = z.And(invariant(head),invariant(item),item["count"]==1,
        z.Or(ready(full,old,False),ready(full,old,True)),words(need0,need1),
        item["needsT"]==bit(need0>0),item["needsM"]==bit(need1>0))
    keys = ["debt","release","got","paid"]
    names = [k+s for s in "TM" for k in keys]+["creditT","creditM"]
    states = [k+s for s in "TM" for k in "dfgp"]+["credT","credM","counts"]
    def counters(row):
        return packed(row["needsT"],row["needsM"],old["staleT"],old["staleM"])
    def value(row,k):
        if k=="counts":
            return counters(row)
        return row[k]+(old["other_"+k] if k.startswith("credit") else 0)
    for state,k,code in zip(states[:-1],names,codes,strict=True):
        env["st_"+state] = value(head,k)
        env[code] = item[k]
    env["st_counts"] = counters(head)
    p = fragment(lines[start:start+40],env)
    before,after,args = {},{},{}
    for state,k,idx in zip(states,names+["counts"],out,strict=True):
        require(f"let step_carry_{state}:u64 = calc{idx}" in lines and
                f"st_{state} = step_carry_{state}" in lines,"step carry "+state)
        before[k] = value(head,k)
        after[k] = p[idx]
        args["add_"+k] = item[k] if k!="counts" else packed(item["needsT"],item["needsM"],0,0)
    label = f"Trade {tag} paired prefix"
    prove(label+" complete update",domain,z.And(p.ok,words(*env.values()),
        *(v==value(full,k) for k,v in after.items())))
    return observe(project,"trade_path_fill",len(after),args,before,after,domain,label)


def affords(row,old):
    terms = []
    for s in "TM":
        x = side(row,s)
        free,other,mm,im,credit = [old[k+s] for k in
                                  ("free","other","other_mm","other_im","other_credit")]
        cost = x["paid"]-x["got"]
        lost = x["loss"]+cost
        need = x["needs"]!=0
        # The old credit estimate is calculated on the original market
        # pots, but with the booked gains and denominator before payout.
        terms.append(z.Implies(z.Or(need,cost>0),z.And(old["stale"+s]==0,other==mm,
            lost+x["upper_mm"]<=free+x["here"],
            z.Implies(need,lost+im+x["upper_im"]<=free+x["here"]+other+credit+x["estimate"]))))
    return z.And(*terms)


def topups(tag,raw,i,name):
    offsets = 16*i
    state = "finishstate"+str(1+5*i)
    start = raw.index(f"let calc{9+offsets}:u64 = load64({name}, 224 + finish{i}pos)")
    x,l,m,u,g,gap = z.Ints("cash lock mm raw gain previous_gap")
    p = fragment(raw[start+4:start+48],{state:x,9+offsets:l,10+offsets:m,11+offsets:u,12+offsets:g})
    more = least(x,m-l)
    prove(f"Trade {tag} top up {name} induction",z.And(words(x,l,m,u,g,gap),l<=m,
          z.Implies(u==0,m==0)),z.And(p.ok,*p.flags,p[18+offsets]==l+more,
          p[16+offsets]==x-more,z.Implies(p[23+offsets]==1,z.And(l+more==0,m==0,u==0)),
          more+least(x-more,gap)==least(x,m-l+gap)))
    require(raw[start+48]==f"store64(tail({name}), finish{i}pos + 88, calc{18+offsets})" and
            raw[start+55]==f"{state} = calc{24+offsets}","finish lock or capital")
    sums(raw,i,name)


def finish(project,tag,lines,reduce):
    raw = [s.replace("finishcalc","calc") for s in lines]
    start = raw.index("require input_capT >= st_dT else 107")
    row,old = prefix("fills"),prior()
    domain = z.And(invariant(row),ready(row,old,reduce))
    if not reduce:
        domain = z.And(domain,affords(row,old))
    label = f"Trade {tag} "+("reduce at mark" if reduce else "CanTrade")
    env = {}
    for s in "TM":
        env["input_cap"+s] = old["free"+s]
        for k,v in zip("dfgp",("debt","release","got","paid"),strict=True):
            env["st_"+k+s] = row[v+s]
    p = fragment(raw[start:start+16],env)
    states = ("st_dT","calc4","st_gT","st_pT","st_counts","st_dM","calc8","st_gM",
              "st_pM","st_slot","st_credT","st_credM")
    require(raw[start+16:start+28]==[f"var finishstate{i}:u64 = {v}" for i,v in enumerate(states)],
            "actual finish inputs")
    counts = packed(row["needsT"],row["needsM"],old["staleT"],old["staleM"])
    args = {"finishstate4":counts}
    results = []
    observations = []
    for i,s in enumerate("TM"):
        x = side(row,s)
        free,other,mm,im,credit,stale = [old[k+s] for k in
            ("free","other","other_mm","other_im","other_credit","stale")]
        cash = p[4+4*i]
        extra = least(cash,x["mm"]-x["kept"])
        final = cash-extra
        locked = other+x["kept"]+extra
        maintenance,initial = mm+x["mm"],im+x["im"]
        cost = x["paid"]-x["got"]
        need = x["needs"]!=0
        required = z.Or(need,cost>0)
        actual = credit+x["credit"]
        for j,v in enumerate((locked,maintenance,initial)):
            args[f"finish{i}sum{j}"] = v
        for j,v in ((1+5*i,final),(2+5*i,x["got"]),(3+5*i,x["paid"]),(10+i,actual)):
            args[f"finishstate{j}"] = v
        results.extend((final+locked<=MAX,locked<=maintenance,
            cash+x["kept"]+x["loss"]+cost==free+x["here"]+x["realized"],
            z.Implies(required,z.And(stale==0,locked==maintenance)),
            z.Implies(need,initial<=final+locked+actual)))
        observations.append((dict(debt=x["debt"],released=x["release"],got=x["got"],paid=x["paid"],
            target=x["mm"],other=other,mm=maintenance,im=initial,credit=actual,
            needs=x["needs"],stale=stale),dict(free=free,kept=x["kept"]),
            dict(free=final,kept=locked-other)))
    first = raw.index("let calc41:u64 = finishstate4 % 65536")
    stop = raw.index("bid.cash = finishstate1")
    guard = fragment(raw[first:stop],args)
    before = z.And(p.ok,words(*env.values(),*args.values()),*results)
    prove(label+" both cash and margin totals",domain,before)
    prove(label+" both final gates",z.And(domain,before),guard.ok)
    return [observe(project,"trade_path_finish",2,*item,domain,label+" "+s)
            for s,item in zip("TM",observations,strict=True)]


def cushion():
    # A cut side has c contracts and u units. At retirement t of r
    # contracts and issuance d of a, the two rounding errors are
    # E = t*c-r*u, F = a*u-d*c. A full retirement takes the whole
    # position (r=floor(t*c/u)). Partial retirement rounds up.
    c,u,t,r,d,a,h,k = z.Reals("c u t r d a h k")
    E,F = t*c-r*u,a*u-d*c
    base = z.And(c>=0,c<=u,u>0)
    for name,mode in (("full",z.And(r*u<=t*c,t*c<(r+1)*u)),
            ("partial",z.And((t-1)*c<r*u,r*u<=t*c))):
        prove("Trade "+name+" retirement error",z.And(base,mode),
              z.And(E>=0,E<u),"QF_NRA")
    prove("Trade issue error",z.And(base,z.Or(z.And(a==0,d==0),
          z.And(d*c<=a*u,a*u<(d+1)*c))),z.And(F>=0,F<u),"QF_NRA")
    # v is the new row's units, C/U the new side totals, n the
    # agreed size. The row itself absorbs one of the two errors.
    C,U = c-r+a,u-t+d
    for name,v,n,own in (("retiring",h-t,k-r,E),("receiving",h+d,k+a,F)):
        expression = ((k+1)*u-h*c)*U+u*U+own*U-v*(E+F)
        prove("Trade "+name+" conversion identity",z.BoolVal(True),
              ((n+2)*U-v*C)*u==expression,"QF_NRA")
    V,W,e,g,slack = z.Reals("v total own other slack")
    prove("Trade two-unit allowance",z.And(u>0,e>=0,g>=0,g<u,
          W>0,V>=0,V<=W,slack>0),slack*W+u*W+e*W-V*(e+g)>0,"QF_NRA")
    size_n,raw,oi,v,q = z.Reals("new_size new_raw new_oi new_units contracts_up")
    prove("Trade contractsUp within allowance",z.And(raw>0,v*oi<=(size_n+2)*raw,
          (q-1)*raw<v*oi),q<size_n+3,"QF_NRA")
    # Lift through the two ceilings, first the mark then either rate.
    small,big,extra,rate = z.Reals("converted size extra rate")
    prove("Trade allowance through products",z.And(rate>=0,small<=big+extra),
          small*rate<=big*rate+extra*rate,"QF_NRA")
    x,y,z2 = z.Ints("post_product agreed_product extra_product")
    def ceil(v,d):
        return (v+d-1)/d
    for scale in (1000000,10000):
        prove("Trade ceiling subadditive "+str(scale),z.And(x>=0,y>=0,z2>=0,x<=y+z2),
              ceil(x,scale)<=ceil(y,scale)+ceil(z2,scale))
    units,size,up,minimum,by_value,by_size,by_two = z.Ints(
        "units size rounded minimum by_value by_size by_two")
    uncut,changed = z.Bools("uncut post_cut")
    def larger(x,y):
        return z.If(x>=y,x,y)
    cached = z.If(units==0,0,larger(minimum,by_value+z.If(changed,ceil(up,2000000),0)))
    extra = z.If(uncut,0,by_two+ceil(size+2,2000000))
    audit = z.If(size==0,0,larger(minimum,by_size)+extra)
    prove("Trade marginNeeded <= TradeWords.marginOf",z.And(
        words(units,size,up,minimum,by_value,by_size,by_two),z.Implies(size==0,units==0),
        up<=size+2,by_value<=by_size+by_two,
        z.Implies(uncut,z.And(z.Not(changed),up==size,by_value==by_size))),cached<=audit)


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["compiler"]==CURRENT_COMPILER and build["reference"]==UPSTREAM,"trade build")
    bindings,proofs,failures = {},[],[]
    def discharge(check,*args):
        try:
            result = check(*args)
            if result is not None:
                proofs.extend(result if isinstance(result,list) else [result])
        except Exception as error:
            error.add_note(f"Trade {tag} {check.__name__}")
            failures.append(error)

    floors()
    cushion()
    single_fill()
    induction()
    for tag in (11,23):
        key = str(tag)
        row = inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and digest==PINS[tag][1]==row["source_sha256"]==
                build["bindings"][key]["source"]==history["selectors"][key]["source_sha256"],
                "trade path "+key)
        bindings[key] = digest
        source = raw.decode("ascii")
        shape(tag,source)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        first = [s.strip().replace("fn2_calc","calc") for s in source.splitlines()]
        shared = common(tag,lines)
        handoff(tag,lines)
        discharge(scan_flags,tag,first,lines)
        discharge(share,tag,first,True)
        discharge(share,tag,lines,False)
        for i,name in enumerate(("bid","ask")):
            discharge(booking,tag,shared,i)
            discharge(topups,tag,[s.replace("finishcalc","calc") for s in lines],i,name)
            for j,offset in enumerate((72,80)):
                n = 443+40*i+10*j if tag==11 else 546+16*i+j
                require(f"store64(tail({name}), step_tail_{i} + {offset}, calc{n})" in lines,
                        "margin store")
        discharge(joint_payment,project,tag,shared)
        discharge(split_price,tag,shared)
        discharge(flags,tag,shared,lines)
        discharge(carry,project,tag,lines)
        discharge(finish,project,tag,lines,False)
        if tag==11:
            discharge(finish,project,tag,lines,True)
    if failures:
        raise ExceptionGroup("Trade source obligations",failures)
    require(len(proofs)==10,"expected settlement, carry and both closing guards")
    return dict(targets=["TradeOp11.TradingWorks","TradeOp11.ReducingAtTheMarkWorks",
                         "TradeOp23.AnsweredTradesWork"],source_sha256=bindings,
                contracts=proofs,scope=__doc__,whole_call_admission=False,formal_equivalence=False)
