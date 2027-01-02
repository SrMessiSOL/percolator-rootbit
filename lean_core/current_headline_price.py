"""Headline 4d, 4h, 4i, 4j at the generated records and history arithmetic.

Bind creation, the price budget, the funding and both index updates, the
two trade premium stamps, and uncut maintenance margin to the actual rows.
Prove the arithmetic invariants for Takes, the exact four windows, the
signed funding bill, and both keeper measures. The history inductions
are conditional on stable live market identity, the source cuts and the
local transition cases stated below. They do not establish reachability,
the EntryStep case split, or a theorem about the compiled program.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, TAGS
from current_funding import LIMIT, TOP
from current_premium import Fill, branch
from current_price_call import Invocation, absolute
from rootbit_observations import observations
from source_market import CheckedSource, specification
from source_price import CENTER, PRICE_LIMIT, UNIT, WINDOW, required
from source_walk_close import Fragment


B = 10000
POS = 1000000
SCALE = B*POS
ZERO = z.IntVal(0)
TARGETS = ["Headline.MarginCoversMoves","Headline.OneStepPerUpdate",
           "Headline.AQuickKeeperSavesTheBankruptcyBuffer","Headline.FundingUnderTheCap"]


def pos(x):
    return z.If(x>0,x,0)


def real(label,domain,claim):
    # These are polynomial implications. Proving them for every real
    # assignment also covers every integral assignment at a source cut.
    prove(label,domain,claim,"QF_NRA")


def creation(project,source):
    p = CheckedSource(source)
    allowed,state,frame,_,square,product = specification(p)
    require(frame,"incomplete market creation frame")
    x,y = z.Ints("twelve_squares fee_times_swing")
    move,mm,liq = (p.ix[i,8] for i in (33,9,17))
    def linear(term):
        return z.substitute(term,(product,y),(square,x))
    accepted = z.And(*p.domain,linear(p.ok),0<=x,x<=27000000,0<=y,y<=102000000)
    ceil_x,ceil_y = (x+B-1)/B,(y+B-1)/B
    swing = 5*move+ceil_x
    written = lambda i: p.after["market",i,8]
    prove("MarginRule from Op 2 guards and writes",accepted,z.And(
        linear(allowed),linear(state),written(216)==mm,written(224)==liq,written(240)==move,
        move<=1500,swing+liq+ceil_y<=mm,y<=B*ceil_y))
    return observations(project,"headline_price_margin",4,
        {"balances.key":p.meta["market"]["key"],"balances.mm":ZERO,"balances.fee":ZERO,
         "balances.move_limit":ZERO,"balances.swing":ZERO,"change":move,"maintenance":mm,
         "liquidation":liq,"square_ceil":ceil_x,"fee_ceil":ceil_y},
        {"balances.mm":written(216),"balances.fee":written(224),
         "balances.move_limit":written(240),"balances.swing":swing},None,accepted,
        "Headline.MarginCoversMoves creation")


def rates():
    # Every integral move allowed by MarginRule (including zero).
    # No enumeration of prices, account sizes, slots or margin rates.
    for m in range(1501):
        swing = 5*m+(12*m*m+B-1)//B
        require((B+m)**5<=(B+swing)*B**4 and
                5*(B+m)**3<=(5*B+3*swing)*B**2,"five/three moves "+str(m))
    s,l,m,h = z.Reals("swing liquidation margin extra_fee")
    real("MarginRule leaves room for the fee",
         z.And(s>=0,l>=0,h>=0,l*s<=B*h,s+l+h<=m),
         z.And(s<=m,(B+s)*(B+l)<=B*(B+m)))
    # Relative growth T is the product of (B + limit)/B along a path.
    # Both the current price and initial price plus cumulative loss are
    # bounded by initial price times T. One step extends BOTH bounds,
    # even if an update loses money while the price is falling.
    p,q,a,loss,now,e = z.Reals("price next_price upper total_loss loss_now limit")
    start = z.Real("start")
    real("Takes empty",start>=0,z.And(start<=start*1,start+0<=start*1))
    real("Takes append a budget",
         z.And(start>=0,p>=0,q>=0,e>=0,loss>=0,now>=0,p<=a,start+loss<=a,
               (q-p)*B<=p*e,now*B<=p*e),
         z.And(q*B<=a*(B+e),(start+loss+now)*B<=a*(B+e)))
    t = z.Real("factor")
    real("Takes price and cumulative loss including final fee",
         z.And(start>=0,loss>=0,q>=0,t>=1,l>=0,m>=0,q<=start*t,
               start+loss<=start*t,t*(B+l)<=B+m),loss*B+q*l<=start*m)
    # Rounding in Outlasts: both left quotients are floors. On the
    # right the value is rounded up before the final floor.
    u,v,w,lost,fee = z.Reals("units value_floor value_ceil loss_floor fee")
    real("Outlasts scale the price inequality",
         z.And(u>=0,start>=0,q>=0,loss>=0,l>=0,m>=0,loss*B+q*l<=start*m,
               v*POS<=u*q,u*start<=w*POS,lost*POS<=u*loss,fee*B<=v*l),
         (lost+fee)*B<=w*m)
    bill,num = z.Ints("total_cost margin_numerator")
    prove("Outlasts final floor",z.And(bill>=0,bill*B<=num),bill<=num/B)


def gap_bounds():
    # Sum of move limits, measured in half steps. A gap of two or
    # more can pay for a full move. The first full move costs two.
    move,gap = z.Ints("move gap")
    rate = z.If(z.And(gap==1,move>1),move/2,move)
    prove("Covers one slot",z.And(move>=0,move!=1),2*z.If(move>1,move/2,move)<=move)
    base = z.And(move>=0,gap>=2)
    prove("Covers longer gap uses full move",base,rate==move)
    g,m,s,e,t,slots,room,liq,mm = z.Reals("gap change used limit growth slots room liq mm")
    real("Covers full move cost",z.And(m>=0,g>=2),2*m<=g*m)
    real("Covers first full update",m>=0,z.And(2*m==(0+2)*m,
         (B+m)*(B-m)<=B*B))
    # Growth * (B - sum of limits) <= B. The product is normalized,
    # so an extra update multiplies it by (B + e)/B.
    n = z.Real("gap_sum")
    real("Covers append gap",z.And(t>=0,s>=0,e>=0,m>=0,n>=0,g>=1,
         2*s<=(n+2)*m,2*e<=g*m,t*(B-s)<=B),
         z.And(2*(s+e)<=(n+g+2)*m,t*(B+e)*(B-s-e)<=B*B))
    real("Covers budget for every allowed gap list",z.And(
         n>=0,slots>=n+1,m>=0,s>=0,room>=0,2*s<=(n+2)*m,
         (slots+1)*m*(B+room)<=room*2*B),s*(B+room)<=room*B)
    real("Covers room implies Outlasts",z.And(t>=1,s>=0,room>=0,liq>=0,mm>=0,
         s*(B+room)<=room*B,t*(B-s)<=B,(B+room)*(B+liq)<=(B+mm)*B),
         t*(B+liq)<=B+mm)
    a,b = z.Ints("sum_gap slot_count")
    prove("Covers strict integral endpoint",z.And(a>=0,a<b),a+1<=b)


def windows():
    """Exact integer induction on remaining gap slots and counterpaths."""
    results = {}
    for move,slots in ((25,71),(20,89),(12,149),(8,224)):
        def rate(g):
            return move//2 if g==1 else move
        # worst[k] / B**k bounds every product with positive gaps
        # summing to AT MOST k. Enumerate the first gap (or no gap),
        # using the already verified shorter suffix in every case.
        worst = [1]
        for k in range(1,slots):
            top = worst[k-1]*(B+rate(1))
            if k>=2:
                top = max(top,worst[k-2]*(B+move)*B)
            require(B**k<=top and all(
                worst[k-g]*(B+rate(g))*B**(g-1)<=top for g in range(1,k+1)),
                "window induction "+str(k))
            worst.append(top)
        require((B+move)*worst[-1]*(B+50)<=(B+1000)*B**slots,"window "+str(move))
        # MarginTight uses one position of POS units. The counterpath
        # uses actual floors at every update, with the maximum fee.
        gaps = [2]*35+[1] if move==25 else [1]*slots
        require(sum(gaps)==slots and min(gaps)>0,"wrong counterexample length")
        price = start = 10**11
        loss = 0
        for limit in [move]+[rate(g) for g in gaps]:
            charge = price*limit//B
            price += charge
            loss += charge
        fee = POS*price//POS*50//B
        margin = ((POS*start+POS-1)//POS)*1000//B
        require(price-start==loss and POS*loss//POS+fee>margin,"counterpath "+str(move))
        results[str(move)] = dict(slots=slots,extra_slot=dict(gaps=gaps,start=start,
                                        end=price,loss=loss,fee=fee,margin=margin))
    return results


def price_regions(p):
    """Use the actual live registers and stores of current_price_call."""
    m,r,w = p.before_word,p.reg,p.after_word
    mark,quote,change = m(280),p.ix[1,8],m(240)
    empty = z.And(*(m(i)==0 for i in (320,328,336,344)))
    base = z.And(*p.domain,mark<=PRICE_LIMIT,change<=1500,required(p))
    delta = absolute(quote-mark)
    speed = z.If(z.And(p.clock-m(288)==1,change>1),change/2,change)
    cap = p.values["budget_num"]/B
    b = z.And(base,p.links["budget"],p.gates["budget"],z.Not(empty),
              p.values["budget_num"]<=PRICE_LIMIT*1500)
    prove("Headline emitted price room with a nonempty side",b,z.And(
        p.operands["budget_num"][0]==mark,p.operands["budget_num"][1]==speed,
        speed<=change,delta<=cap,cap<=TOP,r(16)==(cap-delta)*B,
        r(31)==delta*B,r(5)==z.If(quote>=mark,1,0)))
    # For arbitrary integral nonnegative products the same order holds
    # after division. A full step is therefore an upper bound on a half.
    price,half,full = z.Reals("old_mark limit full_limit")
    real("Headline budget numerator monotone",z.And(price>=0,half>=0,half<=full),
         price*half<=price*full)
    x,y = z.Ints("allowed_product full_product")
    prove("Headline budget floors",z.And(0<=x,x<=y),z.And(x/B<=y/B,(x/B)*B<=x))

    # The clock and both indices are written after the fee. The ceiling
    # cut uses the fee times perUnit, rounded up at the old mark.
    accrued = m(448)+z.If(m(296)>=CENTER,r(87),-r(87))
    amount = z.If(empty,0,absolute(accrued-CENTER))
    num,charged = p.values["funding_num"],p.values["charged"]
    fee = least(r(16),num/UNIT)
    den = z.If(mark==0,1,mark)
    limit = r(41)*WINDOW
    left = least(amount-charged,limit)
    domain = z.And(base,words(r(16),r(41),r(87),charged),r(41)<=TOP,r(87)<=LIMIT,
                   absolute(m(448)-CENTER)<=2*LIMIT,charged<=amount,
                   0<=num,num<=3*LIMIT*PRICE_LIMIT,
                   z.Implies(z.Or(mark==0,amount==0),num==0),p.links["funding"])
    prove("Headline billed operands and actual funding store",domain,z.And(
          p.gates["funding"],r(89)==accrued,r(106)==amount,r(113)==fee,r(113)<=r(16),
          r(109)==z.If(accrued<CENTER,1,0),
          z.Implies(z.Or(empty,mark==0,accrued==CENTER),r(113)==0),
          p.operands["charged"][0]==fee*UNIT+den-1,p.operands["charged"][1]==den,
          w(448)==CENTER+z.If(accrued<CENTER,-left,left)))
    # Empty markets have no position to which the budget applies. Their
    # mark can jump, but the fee, charged amount and remaining debt are zero.
    known = z.And(base,words(r(113),r(109)),r(109)<=1,r(5)==z.If(quote>=mark,1,0),
                  r(31)==delta*B,z.If(empty,r(113)==0,
                    z.And(words(cap),cap<=TOP,delta*B+r(113)<=cap*B)))
    change_k = (quote-mark)*B+z.If(r(109)==1,r(113),-r(113))
    prove("Headline price move plus funding fits a single budget",
          z.And(known,p.links["step"]),z.And(p.gates["step"],
          words(r(127),r(132)),r(127)<=1,r(132)==absolute(change_k),
          z.If(r(127)==1,r(132),-r(132))==change_k,
          z.Implies(z.Not(empty),r(132)<=cap*B),w(280)==quote,w(288)==p.clock))

    # Quotient and remainder of contracts * step / units. Under Uncut
    # the two counts are identical, including the zero-raw convention.
    c,s,u,q,rem = z.Reals("contracts magnitude denominator quotient residue")
    division = z.And(0<=c,c<=u,u>=1,s>=0,q>=0,rem>=0,rem<u,c*s==q*u+rem)
    real("Headline clipped index division",division,z.And(q<=s,
         z.Implies(q==s,rem==0),z.Implies(c==u,s<q+1)))
    step,quot = z.Ints("index_step index_quot")
    prove("Headline uncut quotient",z.And(0<=quot,quot<=step,step<quot+1),quot==step)
    for name,n,at in (("long",0,0),("short",37,8)):
        raw,oi = m(336+at),m(320+at)
        units = z.If(raw==0,1,raw)
        win = r(127)==int(name=="long")
        num,q,whole = (p.values[name+"_"+field] for field in ("num","q","whole"))
        frac = num-whole
        signed = w(304+at)-m(304+at)
        amount = z.If(win,signed,-signed)
        bounds = z.And(*p.domain,oi<=raw,raw<=10**16,words(r(127),r(132)),r(127)<=1,
                       r(132)<=10**16,0<=num,num<=MAX**2,0<=whole,whole<=MAX**2,
                       words(frac,q),frac<units,q<=r(132),z.Implies(q==r(132),frac==0),
                       z.Implies(oi==raw,q==r(132)),p.links[name],p.gates[name])
        prove("Headline "+name+" actual side amount and carry",bounds,z.And(
              r(139+n)==units,r(144+n)==z.If(raw==0,1,oi),
              p.operands[name+"_num"][1]==r(132),r(146+n)==q,r(149+n)==frac,
              0<=amount,amount<=r(132),z.Implies(oi==raw,amount==r(132))))
    return base,empty,cap,change_k


def price_contracts(project,p):
    base,empty,cap,gain = price_regions(p)
    m,r,w = p.before_word,p.reg,p.after_word
    key = p.meta["market"]["key"]
    k,j,after_k,after_j = m(304),m(312),w(304),w(312)
    delta = absolute(w(280)-m(280))
    a,b = absolute(after_k-k),absolute(after_j-j)
    win = r(127)==1
    # Project the just-proved signed amounts. Allow independent carries
    # in the larger domain: a cut can reduce either movement.
    moves = z.And(base,words(r(109),r(113),r(127),r(132),after_k,after_j),
                  r(109)<=1,r(127)<=1,r(132)==absolute(gain),
                  z.If(win,r(132),-r(132))==gain,
                  a<=r(132),b<=r(132),after_k==k+z.If(win,a,-a),
                  after_j==j+z.If(win,-b,b))
    held = z.And(moves,z.Not(empty),words(cap),cap<=TOP,delta*B+r(113)<=cap*B)
    prove("Headline one side falls including a carry",held,z.And(
          pos(k-after_k)+pos(j-after_j)<=cap*B,delta<=cap))
    step = observations(project,"headline_price_step",6,
        {"balances.key":key,"balances.mark":m(280),"balances.long_k":k,
         "balances.short_k":j,"balances.step":ZERO,"quote":w(280),"budget":cap,
         "fee":r(113),"shorts_pay":r(109),"long_amount":a,"short_amount":b},
        {"balances.mark":w(280),"balances.long_k":after_k,
         "balances.short_k":after_j,"balances.step":r(132)},None,held,
        "Headline.OneStepPerUpdate combined price and funding")

    # On uncut sides (and only there) use fundingTaken from both actual
    # index stores. OwedAt at the new last slot has no additional terms.
    fee,charged,limit = r(113),p.values["charged"],r(41)*WINDOW
    accrued = z.If(empty,CENTER,r(89))
    amt = absolute(accrued-CENTER)
    residual = least(amt-charged,limit)
    taken_long = (w(280)-m(280))*B+k-after_k
    taken_short = (m(280)-w(280))*B+j-after_j
    uncut = z.And(moves,m(320)==m(336),m(328)==m(344),a==r(132),b==r(132),
                  words(r(89),charged,r(41)),r(41)<=TOP,charged<=amt,
                  r(109)==z.If(r(89)<CENTER,1,0),z.Implies(amt==0,fee==0),
                  w(448)==CENTER+z.If(accrued<CENTER,-residual,residual))
    prove("Headline fundingTaken both uncut indices",uncut,z.And(
          taken_long==z.If(accrued<CENTER,-fee,fee),taken_short== -taken_long))
    funding = observations(project,"headline_price_funding",3,
        {"balances.key":key,"balances.owed":m(448),"balances.long_debit":ZERO,
         "balances.short_debit":ZERO,"accrued":accrued,"charged":charged,
         "limit":limit,"fee":fee},
        {"balances.owed":w(448),"balances.long_debit":pos(taken_long),
         "balances.short_debit":pos(taken_short)},None,uncut,
        "Headline.FundingUnderTheCap positive index bills")
    return [step,funding]


def funding_frames(history,sources):
    rows = history["selectors"]
    def writers(fields):
        return sorted(int(k) for k,row in rows.items() if any(
            lo<a+8 and hi>a for a in fields for _,lo,hi in row["market_write_ranges"]))
    require(writers([216,224,240,272])==[2],"unexpected continuing margin or funding rule writer")
    require(writers([280,288,304,312])==[2,4],"price writer changed")
    require(writers([296,440,448])==[2,4,11,15,23],"funding writer changed")
    require(writers([392])==[2,8,12,16,17,24,25],"bankruptcy buffer writer changed")
    # A takeover writes the three values it read. Ordered non-aliasing
    # of visits is the same premise as in the portfolio and trade audits.
    lines = [s.strip() for s in sources[15].splitlines()]
    for field,n in (("premiumEwma",12),("premiumSlot",23),("fundingOwed",24)):
        read = f"let step_read_{n}:u64 = market.{field}"
        save = f"market.{field} = step_read_{n}"
        require([s for s in lines if s.startswith("market."+field+" = ")]==[save]
                and lines.count(read)==1 and lines.index(read)<lines.index(save),
                "takeover funding frame")
    # PremiumMoves checks the arithmetic of area. Here apply its store
    # directly to fundingOwedBy at this very slot. A new stamp has zero
    # counted terms, an unchanged stamp keeps the existing interval.
    fee,moved,prior,slot,since,rate,raw_l,raw_s,area,debt = z.Ints(
        "commission moved premium slot since rate long_raw short_raw area debt")
    old = debt-CENTER+z.If(prior>=CENTER,area,-area)
    for tag in (11,23):
        fill = Fill(tag,sources[tag])
        state,domain = branch(fill,fee,moved,prior,slot,since,rate,raw_l,raw_s,area,debt)
        active = z.And(fee!=0,moved!=0)
        after = state[418]-CENTER+z.If(active,0,z.If(prior>=CENTER,area,-area))
        prove("Headline funding after stamp "+str(tag),domain,z.And(
              z.Implies(active,state[417]==slot),
              z.Implies(z.Not(active),z.And(state[417]==since,state[416]==prior)),
              pos(after)<=pos(old),pos(-after)<=pos(-old)))


def funding_history():
    # The generated positive-price quotient is floor((fee*UNIT+mark-1)/mark).
    # The strict upper division bound tightens by one for integer amounts.
    a,b = z.Ints("ceiling_numerator next_multiple")
    prove("Funding integral ceiling",a<b,a+1<=b)
    fee,price,paid,highest,amount,residue = z.Reals(
        "fee price charged highest magnitude residue")
    real("Funding ceiling pays the fee",z.And(price>=1,paid>=0,fee>=0,
         fee*UNIT+price<=(paid+1)*price),fee*UNIT<=paid*price)
    real("Funding one bill at the highest price",z.And(
         price>=0,price<=highest,fee>=0,paid>=0,residue>=0,paid+residue<=amount,
         fee*UNIT<=price*paid),fee*UNIT+highest*residue<=highest*amount)
    # On the side receiving the fee this step's fundingTaken decreases.
    # Its positive debt before and after are both zero. Empty markets
    # reset both debits and debt, and zero mark gives zero funding.
    real("Funding receiving side",z.And(fee>=0,amount>=0,residue>=0,highest>=0),
         -fee*UNIT+highest*pos(-residue)<=highest*pos(-amount))

    now,later,last,since = z.Ints("now later last since")
    def count(t,stamp,priced):
        start = z.If(stamp>priced,stamp,priced)
        return pos(priced+least(pos(t-priced),WINDOW)-start)
    t,u = count(now,since,last),count(later,since,last)
    prove("Funding slot growth and empty interval on stamp",z.And(
          words(now,later,last,since),now<=later),z.And(
          t<=u,u-t<=later-now,count(now,now,last)==0,count(now,since,now)==0))

    # Induct over the suffix appended to List.range' in Funding.owedAt.
    premium,speed,i,top = z.Reals("premium speed offset top")
    real("Funding every faded term",z.And(speed>=0,i>=0,premium>=0,premium<=top),
         z.And(0<=pos(premium-speed*i),pos(premium-speed*i)<=top))
    n,total,term,dt = z.Reals("terms total term elapsed")
    real("Funding empty suffix",top>=0,0<=top*0)
    real("Funding append one elapsed term",z.And(
         n>=0,top>=0,total>=0,total<=top*n,term>=0,term<=top),
         total+term<=top*(n+1))
    real("Funding elapsed term count",z.And(n>=0,n<=dt,total<=top*n,top>=0),
         total<=top*dt)
    x,y,inc = z.Ints("due_before due_after allowance")
    prove("Funding either sign over time",z.And(inc>=0,-inc<=y-x,y-x<=inc),
          z.And(pos(y)<=pos(x)+inc,pos(-y)<=pos(-x)+inc))
    prev,nxt = z.Reals("before_bill after_bill")
    real("Funding time price weighting",z.And(prev>=0,nxt>=0,highest>=0,nxt<=prev+total),
         highest*nxt<=highest*prev+highest*total)

    # One call has zero elapsed slots. Between calls use rate = highest
    # times the unchanged top. Let bill = fundingTaken*UNIT + highest*due.
    first,old,new,rate,start,slot,end = z.Reals("first old new rate start slot end")
    real("Funding history base",rate>=0,first<=first+rate*(start-start))
    real("Funding history append",z.And(rate>=0,start<=slot,slot<=end,
         old<=first+rate*(slot-start),new<=old+rate*(end-slot)),
         new<=first+rate*(end-start))
    k,k2,d,d2 = z.Reals("taken_initial taken_final positive_initial positive_final")
    real("FundingUnderTheCap final projection",z.And(highest>=0,d>=0,d2>=0,top>=0,dt>=0,
         k2*UNIT+highest*d2<=k*UNIT+highest*d+highest*top*dt),
         (k2-k)*UNIT<=highest*(d+top*dt))


def margin_cut(project,sources):
    # The uncut conversion follows the raw-basis branch. Keep the
    # emitted casts, the two independent ceilings and the minimum.
    def shifted(tag):
        return [""]+[line.strip().replace("look_","") for line in sources[tag].splitlines()]
    lines = shifted(10)
    require(lines[47:627]==shifted(12)[47:627],"margin settlement mismatch")
    for tag,second in ((10,685),(12,681)):
        require(shifted(tag)[second:second+580]==lines[47:627],"margin visit mismatch")
    require(all(line in lines[47:129] for line in (
        "let calc18:u64 = market.mark","let calc20:u64 = market.mm",
        "let calc21:u64 = market.minimum","let calc2:u64 = load64(portfolio, base + 48)")),
        "margin source operands")
    units,raw,minimum,x,y = z.Ints("position_units side_raw minimum value_product margin_product")
    # The conversion division is unreachable when oi = raw. Replace
    # just that subexpression with a word and prove the branch first.
    cut = lines[332:406]
    for at,term,name in (
        (341,"(u128(calc2) * u128(calc28) + u128(calc31 - 1)) / u128(calc31)","u128(0)"),
        (346,"u128(calc92) * u128(calc18)","u128(value_product)"),
        (349,"u128(calc94) * u128(calc20)","u128(margin_product)")):
        require(term in cut[at-332],"margin cut "+str(at))
        cut[at-332] = cut[at-332].replace(term,name)
    p = Fragment(cut,{2:units,31:raw,28:raw,21:minimum,"value_product":x,"margin_product":y})
    value,share = (x+POS-1)/POS,(y+B-1)/B
    base = z.And(words(units,raw,minimum),units>0,units<=raw,0<=x,x<=MAX**2,0<=y,y<=MAX**2)
    prove("Quick keeper uncut units and two ceilings",base,z.And(
          p[89]==1,p[92]==units,p.ok==words(value,share),
          z.Implies(p.ok,z.And(p[94]==value,p[96]==share,p[109]>=share,
                               x<=value*POS,y<=share*B))))
    return observations(project,"headline_price_full",2,
        {"balances.key":ZERO,"balances.margin":ZERO,"units":units,
         "minimum":minimum,"share":share},{"balances.margin":p[109]},None,z.And(base,p.ok),
        "Headline.AQuickKeeperSavesTheBankruptcyBuffer initial uncut margin")


def liquidation(project,source):
    from current_walk import writes
    lines = [""]+[s.strip().replace("look_","") for s in source.splitlines()]
    rise,fall,prior,owed,lock = z.Ints("rise fall prior owed lock")
    book = Fragment(lines[216:282]+lines[308:332],{
        49:rise,65:fall,4:prior,34:owed,5:lock})
    loss = pos(fall-prior)
    short = pos(loss-lock)
    dom = z.And(words(rise,fall,prior,owed,lock),prior<=owed,z.Or(rise==0,fall==0))
    prove("Headline 12 loss beyond prior gain and lock",dom,z.And(
        book.ok,book[74]==loss,book[88]==short,z.Implies(short>0,book[85]==0)))

    # The debt handoff gives the exact amount missing. The available
    # portfolio money can be any word in this projection.
    free,pool,cross,lent,mm,kept,due = z.Ints("free pool cross lent margin kept due")
    pay = Fragment(lines[1281:1367],{88:due,109:mm,128:kept,154:cross,157:pool,158:lent,
                                      "free":free,"spare":ZERO})
    valid = z.And(words(free,pool,cross,lent,mm,kept,due),kept<=mm,
                  z.Implies(due>0,kept==0),pay.ok)
    prove("Headline 12 available capital pays first",valid,z.And(
          pay[175]==pos(due-free),z.Implies(pay[175]>0,pay[182]==0)))

    args = {n:z.Int("close_"+str(n)) for n in
            (1,2,7,11,12,13,18,25,28,31,37,39,40,41,109,126,159,170,172,173,
             174,175,182,193,248,"spare","walk_slot")}
    args[23] = z.If(args[7]==0,1,0)
    missing,stake,buffer = args[175],args[182],args[40]
    trigger = Fragment(lines[1398:1466],args)
    base = z.And(words(*args.values()),z.Implies(missing>0,stake==0))
    prove("Headline missing implies close attempt",base,z.And(trigger.ok,*trigger.flags,
          trigger[215]<=1,z.Implies(missing>0,trigger[215]==0),
          z.Implies(z.And(missing==0,trigger[215]==0),args[7]==0)))
    first,dest = writes(lines)
    attempt = z.Int("no_closure")
    close = Fragment(lines[1466:1609]+lines[1623:first],{**args,215:attempt})
    base = z.And(base,words(attempt),attempt<=1,z.Implies(missing>0,attempt==0),
                 z.Implies(z.And(missing==0,attempt==0),args[7]==0))
    prove("Headline closure flag operands",base,z.And(*close.flags))
    success = z.And(base,close.ok,*close.stale)
    after = close[dest["buffer"]]
    surrendered = z.If(z.And(missing==0,attempt==0),stake,0)
    prove("Headline closing buffer and removed position",success,z.And(
        after==z.If(missing>0,pos(buffer-missing),buffer+surrendered),
        z.Implies(after<buffer,z.And(close[dest["clear"]]==1,buffer-after<=missing))))
    # Insert the proved debt and shortBy handoffs in this actual store.
    trace = z.And(success,dom,words(free),missing==pos(short-free))
    return observations(project,"headline_price_missing",3,
        {"balances.key":ZERO,"balances.buffer":buffer,"balances.shortfall":ZERO,
         "balances.missing":ZERO,"gain":prior,"lock":lock,"free":free,
         "fall":fall,"surrendered":surrendered},
        {"balances.buffer":after,"balances.shortfall":book[88],"balances.missing":missing},
        None,trace,"Headline.OneStepPerUpdate rounded shortfall on liquidation")


def keeper_loss():
    # Open PnL in units of POS*K_SCALE, before division. Both measures
    # clip only losses at MAX, as does Portfolio.resultOf. At the lower
    # endpoint Euclidean integer division rounds the loss upwards.
    x,y,gain,locked,headroom,extra = z.Ints("open after_open gain locked headroom extra")
    def net(v):
        return pos(least(-v,MAX*SCALE)-gain*SCALE)
    def owes(v):
        return pos(net(v)-locked*SCALE)
    result = z.If(x/SCALE< -MAX,-MAX,least(x/SCALE,headroom))
    loss = pos(-result-gain)
    short = pos(loss-locked)
    dom = words(gain,locked,headroom)
    prove("LateKeeper booking and rounding unit",dom,z.And(
          net(x)<=loss*SCALE,loss*SCALE<=net(x)+SCALE,
          owes(x)<=short*SCALE,short*SCALE<=owes(x)+SCALE,
          z.Implies(short==0,owes(x)==0),owes(ZERO)==0))
    prove("Keeper open loss changes by at most the index fall",
          z.And(dom,extra>=0,x-y<=extra),z.And(
              net(y)<=net(x)+extra,owes(y)<=owes(x)+extra))
    missing = z.Int("missing")
    prove("LateKeeper closing pays at most owes plus one",
          z.And(dom,missing>=0,missing<=short),missing*SCALE<=owes(x)+SCALE)

    # For a price update all these entries are unchanged. The only
    # side charged is the one whose index fell, never both.
    entry,k,k2,r,fall = z.Reals("entry index index_after basis fall")
    real("LateKeeper exact open difference",z.And(r>=0,fall>=0,k-k2<=fall),
         r*(k-entry)-r*(k2-entry)<=r*fall)
    n,s,after,old = z.Reals("accumulated_units sum_before sum_after old")
    added = z.Real("new")
    real("LateKeeper sum empty",fall>=0,0<=0*fall)
    real("LateKeeper append a position on the falling side",
         z.And(n>=0,r>=0,fall>=0,after<=s+n*fall,added<=old+r*fall),
         after+added<=s+old+(n+r)*fall)
    raw,price,move,value,one = z.Reals("side_raw mark move value one_step")
    real("LateKeeper whole side cost",z.And(0<=n,n<=raw,price>=0,move>=0,
         fall>=0,fall<=price*move,raw*price<=value*POS,value*move<=one*B),
         n*fall<=one*SCALE)
    units_mark,notional,change = z.Ints("units_mark notional step_numerator")
    prove("StepWithin integer floors",z.And(units_mark>=0,change>=0,
          units_mark/POS+1<=notional),z.And(
          units_mark<=notional*POS,change<=(change/B+1)*B))


def quick_keeper():
    # Work in normalized units g = G j / N, N = B**free > 0.
    # The recurrence starts at 0 and gives 1+g = ((B+move)/B)**j.
    # MarginPays bounds its endpoint. Monotonicity bounds every prefix.
    change,g,earlier,margin = z.Reals("change remaining previous maintenance")
    real("Quick keeper zero remaining",g==0,1+g==1)
    recursion = z.And(change>=0,g>=0,B*earlier==change+(B+change)*g)
    real("Quick keeper cover successor",recursion,
         z.And(earlier>=g,B*(1+earlier)==(B+change)*(1+g)))
    real("Quick keeper MarginPays prefixes",z.And(
         recursion,margin>=0,B*(1+earlier)<=B+margin),
         z.And(B*g<=margin,B*earlier<=margin))
    require(B*(B+5)**49<=(B+250)*B**49,"49 update margin example")

    # Settlement at entry gives zero open loss. Under Uncut the raw
    # units are exactly the contracts passed to both margin ceilings.
    x,value,lock = z.Reals("raw_value ceiling_value locked")
    real("Quick keeper full uncut margin",z.And(
         x>=0,value>=0,margin>=0,g>=0,B*g<=margin,
         x<=value*POS,value*margin<=lock*B),x*B*g<=lock*SCALE)
    net,reserved,held = z.Reals("net reserved held")
    def wants(book,reserve,cash):
        return pos(book+reserve-cash*SCALE)
    real("Quick keeper settled full position",z.And(
         held>=0,reserved>=0,reserved<=held*SCALE),wants(0,reserved,held)==0)
    real("Quick keeper covers present shortfall",z.And(
         net>=0,reserved>=0,held>=0),pos(net-held*SCALE)<=wants(net,reserved,held))

    # One price consumes one remaining term. No collateral moves.
    p,p2,q = z.Reals("mark updated budget")
    real("Quick keeper one unit consumes the cover",z.And(
         recursion,p>=0,q>=0,B*q<=p*change,p2>=0,p2<=p+q),
         B*q+B*p2*g<=B*p*earlier)
    raw,step,now,later = z.Reals("basis step now later")
    real("Quick keeper open plus future loss",z.And(
         raw>=0,step>=0,now>=0,later>=0,step+later<=now),
         raw*step+raw*later<=raw*now)
    net2 = z.Real("next_net")
    real("Quick keeper wants never grows at a price",z.And(
         net>=0,net2>=0,held>=0,step>=0,net2<=net+step,step+later<=now),
         wants(net2,later,held)<=wants(net,now,held))

    # Off-price, a changed surviving leg is settled. A full lock has
    # zero wants. A smaller leg uses 4c, with two rounding units: one
    # for the booking, the other for proportional lock retention.
    loss,r,u,keep,new,unit,w = z.Reals("loss old_raw new_raw kept post unit old_wants")
    real("Quick keeper booking while reducing",z.And(
         net>=0,held>=0,loss>=0,loss*SCALE<=net+SCALE,reserved>=0,
         keep==pos(held-loss),w==wants(net,reserved,held)),
         reserved-keep*SCALE<=w+SCALE)
    real("Quick keeper proportional lock",z.And(
         r>0,u>=0,u<=r,keep>=0,new>=0,unit>=0,w>=0,
         keep*u<=(new+1)*r,r*unit-keep*SCALE<=w+SCALE),
         wants(0,u*unit,new)<=w+2*SCALE)
    # The integer proportional floor gives exactly this strict bound
    # when the remaining lock is below the new margin.
    floor,locked,mm = z.Ints("proportional stored margin")
    prove("Quick keeper alternatives of 4c",z.And(
          words(locked,mm),floor>=0,least(floor,mm)<=locked,locked<mm),floor<=locked)
    den,prod,k = z.Reals("divisor product rounded")
    real("Quick keeper rounded retention",z.And(
         den>0,prod>=0,k>=0,k<=new,prod<(k+1)*den),prod<=(new+1)*den)


def keeper_history():
    # For every distinct subset the transition compares the new sum
    # with the corresponding old sublist. At a close, omit that account
    # from the sublist and insert it once into the old list.
    a,b,n,x,y = z.Reals("previous_sum current_sum changed old_item new_item")
    real("Keeper empty subset",n>=0,0<=n*0)
    for extra in (0,2*SCALE):
        real("Keeper append unmodified or settled leg "+str(extra),z.And(
             n>=0,a>=0,b>=0,b<=a+n*extra,x>=0,y>=0,y<=x+extra),
             b+y<=a+x+(n+1)*extra)
    distinct = z.And(n>=0,n<=2,a>=0,b>=0,b<=a+n*(2*SCALE))
    real("Quick keeper two changed portfolios",distinct,b<=a+4*SCALE)
    # Without the bankruptcy-buffer key the only decrease on a live
    # market is the closing branch on 12. Use zero for gone in the
    # nondecreasing case. The post-state of a removed row has no need.
    start,buffer,next_buffer,gone,allowed = z.Reals(
        "start_buffer buffer next_buffer gone budget")
    def within(total,pot,budget):
        return total+(start-pot)*SCALE<=budget*SCALE
    real("Keeper initial zero need",start>=0,within(0,start,0))
    real("Keeper time and unchanged records",z.And(within(a,buffer,allowed),
         b<=a,next_buffer>=buffer),within(b,next_buffer,allowed))
    for phase,growth,extra in (("late",0,1),("quick",4*SCALE,8)):
        transition = z.And(a>=0,b>=0,gone>=0,b<=a+growth,within(gone+a,buffer,allowed),
                           (buffer-next_buffer)*SCALE<=gone+SCALE)
        real("Keeper "+phase+" closure or off-price",transition,
             within(b,next_buffer,allowed+extra))
    one = z.Real("one_step")
    real("OneStepPerUpdate within price",z.And(
         one>=0,b<=a+one*SCALE,within(a,buffer,allowed)),
         within(b,buffer,allowed+one+1))
    real("Quick keeper price and switch to late",z.And(
         b<=a,within(a,buffer,allowed)),within(b,buffer,allowed))
    updates,entries,quick = z.Reals("updates entries quick_length")
    real("Keeper append update to late suffix",z.And(
         updates>=0,entries>=0,one>=0,allowed==updates*one+entries),
         allowed+one+1==(updates+1)*one+(entries+1))
    real("Keeper append nonprice to late suffix",z.And(
         updates>=0,entries>=0,one>=0,allowed==updates*one+entries),
         allowed+1==updates*one+(entries+1))
    real("OneStepPerUpdate empty subset at the end",z.And(
         within(0,buffer,allowed),allowed==updates*one+entries),
         start<=buffer+updates*one+entries)
    real("AQuickKeeperSavesTheBankruptcyBuffer append late suffix",z.And(
         quick>=0,entries>=0,within(0,buffer,8*quick+updates*one+entries)),
         start<=buffer+updates*one+8*(quick+entries))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    require(build["compiler"]==history["compiler"]==CURRENT_COMPILER and
            build["reference"]==history["reference"]==UPSTREAM and
            sorted(map(int,history["selectors"]))==TAGS,"Headline price history")
    sources,hashes = {},{}
    for tag in (2,4,10,11,12,15,23):
        key = str(tag)
        row = inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and not row["linked_only"] and
                row["source_sha256"]==build["bindings"][key]["source"]==
                history["selectors"][key]["source_sha256"]==digest,"Headline source "+key)
        sources[tag],hashes[key] = raw.decode("ascii"),digest

    reports = [creation(project,sources[2])]
    rates()
    gap_bounds()
    examples = windows()
    reports.extend(price_contracts(project,Invocation(sources[4])))
    funding_frames(history,sources)
    funding_history()
    reports.append(margin_cut(project,sources))
    reports.append(liquidation(project,sources[12]))
    keeper_loss()
    quick_keeper()
    keeper_history()
    return dict(targets=TARGETS,contracts=reports,scope=__doc__,source_sha256=hashes,
                exact_windows=examples,history_proved=False,formal_equivalence=False,
                assumptions=[
                    "Decoded disjoint ordered records, checked source semantics, stable market identity, rollback and isolation",
                    "Positions.Limits, Sane per-side raw totals for distinct portfolios and one position per market",
                    "Exact named arithmetic cuts and price effects of current_price_call and current_premium, including the owedAt interval",
                    "For funding, Uncut before each entry and mark at most highest. Passage of time only extends the counted interval",
                    "For keepers, StepWithin, KeySignsNothing, unresolved market, unchanged or settled surviving legs, price preserves portfolios",
                    "For 4h, zero initial shortIn. For 4i, LocksFull, MarginPays, enough free updates and Uncut on the quick prefix",
                    "Off-price quick visits affect at most two portfolios in the watched market. Changed positions have full margin or the proportional lock of 4c",
                    "Ordinary induction on lists and histories using the checked base and successor cases"],
                limitations=[
                    "Exact windows concern Takes and Outlasts, not executable example histories",
                    "Arithmetic inductions over the indicated transitions. No proof of Reached, the complete per-selector case split or compiled execution"])
