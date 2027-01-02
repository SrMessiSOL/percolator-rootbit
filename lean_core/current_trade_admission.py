"""Joint economic part of TradingWorks, ReducingAtTheMarkWorks and AnsweredTradesWork.

Check the ordered buyer and seller bookings, one market receipt and
payout, the two estimates and posted credits, both additions to the
prefix and the guards after the last top-up. Induction is over positive
orders. A row in the first pass with zero quantity belongs to neither
side of that list and its pots are available only for other credit.

Use the decoded Sane ledger and VaultCovers, the passed distinct slots
and the exact Active/Young, order, index, conversion, cost, margin and
division cuts in the companion Offer checks. In 23 the list is the
one in MatcherAnswers. Apply the per-row lemmas in that order, using
the budget of the entire list even at the first row. No successful
finish, receipt, independent per-trader market budget or credit lower
bound is an admission premise. This local composition does not itself
prove transaction setup, traversal, CPI execution or compilation.
"""
import ast
from hashlib import sha256
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_affords import fragment
from current_offer_state import Edges, LABELS, same
from current_trade_path import (
    COLUMNS, SIDE, affords, bit, capacity, funds, invariant, packed, positive,
    prefix, prior, ready, side,
)
from current_trading import chunk, common
from source_offer import PINS, shape
from rb.verify import COMPARE

CAP = 2**57
ZERO = z.IntVal(0)
ONE = z.IntVal(1)
NAMES = ("debt","release","got","paid")


def trace_links(tag,t,lines):
    """Bind the cuts to operands in each actual invocation, not new slots.

    Inspect arithmetic operands by descending only the current statement.
    At a mutable local Edges.local joins the actual predicated assignments.
    The large shared arrays and prior prefix expressions stay opaque.
    """
    e = Edges(tag,t)
    alt = int(tag==23)
    shift = 29*alt
    states = [k+s for s in "TM" for k in "dfgp"]+["credT","credM","counts"]
    inputs = ((549,550,551,552,565,566,567,568,595,603,610) if alt else
              (123,458,296,309,175,498,295,310,535,543,550))
    ops = {ast.Add:z.Z3_OP_ADD,ast.Sub:z.Z3_OP_SUB,ast.Mult:z.Z3_OP_MUL,
           ast.Div:z.Z3_OP_IDIV,ast.Mod:z.Z3_OP_MOD}
    # Bookings, transfers, charges, margin ceilings and credit quotients
    # (including both possible matcher orientations).
    terms = {}
    for line,src in enumerate(lines,1):
        match = re.fullmatch(r"let (step_fn2_calc(\d+)):u(?:64|128) = (.*)",src)
        if not match:
            continue
        n = int(match[2])
        if not (80+shift <= n <= 214+shift or 293+shift <= n <= 312+shift
                or 428+shift <= n <= 498+shift or 513+60*alt <= n <= 543+60*alt):
            continue
        terms[line] = (match[1],ast.parse(match[3],mode="eval").body)
    require(len(terms) >= 30,"missing economic arithmetic")
    start = lines.index("require step_fn2_calc17 == 1 else 32")+1
    stop = lines.index("let step_carry_dT:u64 = step_fn2_calc"+str(544+60*alt))+1
    guards = {line:ast.parse(src[8:].split(" else ")[0],mode="eval").body
              for line,src in enumerate(lines,1)
              if start<=line<stop and src.startswith("require ")}
    for i in range(16):
        row = (i,)
        gate = e.one("let","step_tail_0",row).path
        market = f"market[{i}]."
        for r,k in ((6,"realizedPool"),(7,"insurance"),(8,"totalPosPnl"),(9,"insFronted"),
                    (11,"rewardAccrued"),(13,"markPrice"),(14,"imBps"),(15,"mmBps"),
                    (16,"minMm"),(18,"tradeFeeBps")):
            read = e.one("let","step_read_"+str(r),row)
            same(read.value,t.initial[market+k],"admission pre-market "+k)
            same(read.path,gate,"economic read gate")
        for k in ("realizedPool","insurance","totalPosPnl","insFronted","rewardAccrued"):
            post = e.one("set",market+k,row)
            same(post.path,gate,"economic write gate")
            e.merged(t.initial[market+k],[(gate,post.value)],t.env[market+k],k)
        for name,num in zip(states,inputs,strict=True):
            step = e.get("set","st_"+name,row)[-1]
            same(step.path,gate,"carry on this fill "+name)
            require(z.is_add(step.value),"expected a prefix addition")
            left,right = step.value.children()
            same(left,step.before,"same prior carry "+name)
            e.local(row,num,right,gate)
            output = e.one("let","step_carry_"+name,row)
            same(output.value,step.value,"carry output "+name)
            result = e.one("let","step_fn2_calc"+str(
                         60*alt+(544,545,546,547,552,553,554,555,556,557,551)[states.index(name)]),row)
            same(result.value,step.value,"emitted prefix "+name)
            guard = e.guards[result.line-1,row]
            same(guard.path,gate,"prefix guard path")
            same(guard.value,left <= z.IntVal(MAX)-right,"prefix guard operands")
        def operand(node,v,path):
            if isinstance(node,ast.Name):
                reg = re.fullmatch(r"(step_fn\d+_calc)(\d+)",node.id)
                if reg:
                    e.local(row,int(reg[2]),v,path,reg[1])
                elif node.id.startswith("st_"):
                    prior_value = e.get("set",node.id,row)[-1].before
                    same(v,prior_value,"actual prior operand "+node.id)
                else:
                    # leg_qty occurs in both passes, quote_size only after CPI.
                    reads = e.get("let",node.id,row)
                    require(reads,"unknown economic operand "+node.id)
                    same(v,reads[-1].value,"economic operand "+node.id)
            elif isinstance(node,ast.Constant):
                same(v,z.IntVal(node.value),"economic constant")
            elif isinstance(node,ast.Call):
                require(node.func.id in ("u64","u128"),"unexpected economic cast")
                operand(node.args[0],v,path)
            else:
                require(isinstance(node,ast.BinOp) and z.is_app_of(v,ops[type(node.op)]),
                        "different economic arithmetic")
                operand(node.left,v.arg(0),path)
                operand(node.right,v.arg(1),path)
        for line,(name,node) in terms.items():
            event = e.one("let",name,row)
            require(event.line==line,"economic arithmetic line "+name)
            operand(node,event.value,event.path)
        # Bind every explicit fill test to its actual local operands.
        # Z3 may reflect a comparison when the numeral is on the left.
        for line,test in guards.items():
            event = e.guards[line,row]
            a,b = event.value.children()
            op = COMPARE[type(test.ops[0])]
            left,right = test.left,test.comparators[0]
            def accepts(node,v):
                return not isinstance(node,ast.Constant) or z.eq(v,z.IntVal(node.value))
            if not (z.eq(event.value,op(a,b)) and accepts(left,a) and accepts(right,b)):
                a,b = b,a
            same(event.value,op(a,b),"guard operator "+str(line))
            operand(left,a,event.path)
            operand(right,b,event.path)
        # The denominators for old estimates and post-payment shares
        # may differ. The latter are exactly the stored total and gains.
        due = e.one("set",market+"totalPosPnl",row).value
        for j,role in enumerate(("bid","ask")):
            result = e.one("let","step_fn2_calc"+str(532+60*alt+8*j),row).value
            same(result.arg(1),due,"share of actual remaining total")
            same(result.arg(0).arg(0),e.writes[role][12*i+8].value,
                 "credit follows the posted gain "+role)
    # Identify the final cash guards and both packed counts in this call.
    for i,s in enumerate("TM"):
        current = t.initial[("bid","ask")[i]+".cash"]
        for j,k in enumerate("dfgp"):
            rhs = t.env["st_"+k+s]
            event = e.one("let","finishcalc"+str(i*4+j+1))
            guarded = e.guards[event.line-1,()]
            if k in "dp":
                same(event.value,current-rhs,"subtraction of "+k+s)
                same(guarded.value,current >= rhs,"cash covers "+k+s)
            else:
                same(event.value,current+rhs,"addition of "+k+s)
                same(guarded.value,current <= z.IntVal(MAX)-rhs,"addition fits "+k+s)
            current = event.value
        same(e.one("var","finishstate"+str(1+5*i)).value,current,"cash after full prefix")
        same(e.one("var","finishstate"+str(10+i)).value,t.env["st_cred"+s],
             "credit after full prefix")
    same(e.one("var","finishstate4").value,t.env["st_counts"],"counts after full prefix")
    return dict(local_joins=e.cut_count,expressions=16*len(terms)),list(guards)*16


def bookings(tag,shared):
    # TradeWords.result runs the buyer first. Both signed input moves
    # are the exact rounded products checked in current_offer_index.
    # A cap on the *old* aggregate for the second position is incorrect.
    total,g0,g1 = z.Ints("total g0 g1")
    sane = z.And(words(total,g0,g1),g0+g1 <= total)
    owed = total
    claims,losses,debts = [],[],[]
    locks,free = z.IntVector("locked",2),z.IntVector("free",2)
    for i,(gain,lock) in enumerate(zip((g0,g1),locks,strict=True)):
        n = 52*i
        move = z.Int("price_result_"+str(i))
        rise,fall = least(positive(move),MAX),least(positive(-move),MAX)
        key = "step_read_8" if not i else 114
        prior,held = ((f"step_read_{28+7*i}",f"step_read_{31+7*i}") if tag==11
                      else (52+7*i,55+7*i))
        p = fragment(chunk(shared,103+n,50)+chunk(shared,121+n,18),
                     {key:owed,prior:gain,held:lock,85+n:rise,101+n:fall})
        net = gain+least(rise,MAX-owed)-fall
        booked,loss = positive(net),positive(-net)
        debt = positive(loss-lock)
        sane = z.And(sane,words(lock))
        prove("Admission joint ordered booking "+str(i),sane,z.And(
              p.ok,*p.flags,p[110+n]==loss,p[112+n]==loss-debt,p[123+n]==debt,
              p[121+n]==lock+debt-loss,p[122+n]==booked,
              p[114+n]==owed-gain+booked,words(booked,loss,debt,p[114+n])))
        # Keep the actual first aggregate as the input to the next block.
        owed = p[114+n]
        claims.append(p[122+n])
        losses.append(p[110+n])
        debts.append(p[123+n])
    prove("Admission denominator of tradedCredit",sane,z.And(
          owed == total-g0-g1+sum(claims),sum(claims) <= owed))
    cash = sum(free)+sum(locks)
    pool,cross = z.Ints("pool cross")
    # Projection of the two Ready sums and the common vault. This is
    # an upper bound for the receipts even before any position is paid.
    budget = z.And(sane,words(*free,pool,cross),cash+pool+cross <= MAX,
                   *(d <= f for d,f in zip(debts,free,strict=True)))
    prove("Admission full loss receipts on one market",budget,z.And(
          sum(losses)+pool+cross <= MAX,
          sum(losses)+pool+cross+sum(locks)+sum(debts)-sum(losses) <= MAX))


def receipts(tag,shared):
    # Each party pays twice, first out of the lock and then out of
    # free capital. Repaid lending restores the shared buffer first.
    pool,cross,lent,cap = z.Ints("pool cross lent cap")
    lock,debt,loss = z.Ints("lock debt loss")
    domain = z.And(words(pool,cross,lent,cap,lock,debt,loss),
                   debt==positive(loss-lock),pool+cross+loss<=MAX)
    for i in (0,1):
        n = i*52
        keys = ("step_read_6","step_read_7","step_read_9") if not i else (128,126,129)
        p = fragment(chunk(shared,116+n,22)+chunk(shared,125+n,22),
            {**dict(zip(keys,(pool,cross,lent),strict=True)),112+n:loss-debt,123+n:debt})
        x,y,l = p[128+n],p[126+n],p[129+n]
        repay = least(lent,loss)
        prove("Admission exact two receipts "+str((tag,i)),domain,z.And(
            p.ok,x==pool+loss-repay,y==cross+repay,l==lent-repay,
            x+y==pool+cross+loss,y+l==cross+lent,
            funds(pool,cross,lent,cap)<=funds(x,y,l,cap)))
    a,b = z.Ints("loss_t loss_m")
    repaid = least(a,lent)
    prove("Admission compose four receipts",z.And(
          words(pool,cross,lent,a,b),pool+cross+a+b<=MAX),
          z.And(pool+cross+a<=MAX,repaid+least(b,lent-repaid)==least(lent,a+b)))


def credit():
    # Exact floor projections for both callers of share. Handle a
    # zero denominator and inactive market directly as zero shares.
    g,h,d,f,k,b,c,r,s = z.Reals("g h due pre post old_t old_m new_t new_m")
    domain = z.And(0 <= g,0 <= h,g+h <= d,d > 0,0 <= f,f <= k,k <= d,
          0 <= b,0 <= c,0 <= r,0 <= s,
          b*d <= g*f,c*d <= h*f,r*d <= g*k,s*d <= h*k,
          g*k < (r+1)*d,h*k < (s+1)*d)
    prove("Admission credit on one booked denominator",domain,z.And(
          b <= g,c <= h,b+c <= f,r+s <= k,b < r+1,c < s+1),"QF_NRA")
    i,j = z.Ints("pre post")
    prove("Admission integral credit comparison",i < j+1,i <= j)


def payments(shared):
    # Keep the same pot before, after collection, and after payment.
    # The unchanged sum cross+lent gives the very same front limit.
    x,y,l,limit,a,b,k,h,g0,g1,d,active = z.Ints(
        "pool cross lent limit loss0 loss1 cash0 cash1 gain0 gain1 owed live")
    repaid = least(l,a+b)
    pool,cross,lent = x+a+b-repaid,y+repaid,l-repaid
    pre,available = funds(x,y,l,limit),funds(pool,cross,lent,limit)
    start = shared.index(f"require calc122 <= {MAX} - calc174 else 34")
    p = fragment(shared[start:start+2]+chunk(shared,195,80),{
          122:g0,174:g1,121:k,173:h,166:d,194:available,4:active,
          180:pool,178:cross,181:lent})
    total = x+y+a+b
    base = z.And(words(x,y,l,limit,a,b,k,h,g0,g1,d,active),active<=1,g0+g1<=d,
                 total+k+h<=MAX)
    pay = z.And(active==1,d<=available)
    r,s = z.If(pay,g0,0),z.If(pay,g1,0)
    prove("Admission available funds after both bookings",base,z.And(
          words(pool,cross,lent,available),pre<=available,available<=total,
          available<=pool+MAX-lent,cross+lent==y+l))
    prove("Admission actual payment and remaining denominator",base,z.And(
          p.ok,*p.flags,p[209]==r,p[210]==s,p[211]==k+r,p[212]==h+s,
          p[213]==g0-r,p[214]==g1-s,p[203]==d-r-s,p[202]+p[205]==total-r-s,
          p[202]+p[206]==y+l,
          z.Implies(z.Not(pay),z.And(p[202]==cross,p[205]==pool,p[206]==lent))))
    # The share operands in trace_links use the post-payment fields.
    # In the unpaid branch the denominator and both claims are unchanged.
    # In the other branch both post claims vanish. No credit is counted
    # twice, including payment of a zero gain.
    x0,x1,y0,y1 = z.Ints("estimate0 estimate1 credit0 credit1")
    floor_cuts = z.If(pay,z.And(y0==0,y1==0,x0<=g0,x1<=g1),
        z.If(z.Or(active==0,d==0),z.And(x0==0,x1==0,y0==0,y1==0),
             z.And(x0<y0+1,x1<y1+1,y0+y1<=least(d,available))))
    prove("Admission estimates funded once",z.And(base,words(x0,x1,y0,y1),floor_cuts),
          z.And(x0<=r+y0,x1<=s+y1,r+s+y0+y1<=total))


def margin_cut():
    # Generalize over both orientations: x is held against the trade,
    # y is held with it. The full-close rule matters even when dust
    # from an old cut is the only thing left in a slot.
    x,y,h,j,q,t,d,l,u,m = z.Ints(
        "against with_trade basis_a basis_b qty retired issued left added margin_count")
    r = least(x,q)
    a = q-r
    delta = y+q-x
    size = z.If(delta>=0,delta,-delta)
    uncut = z.Bool("uncut")
    post = h-t+j+d
    guard = z.And(words(x,y,h,j,q,t,d,l,u,m),q>0,x<=h,y<=j,
          z.Or(h==0,j==0),t<=h,z.Implies(x==r,t==h),z.Implies(a==0,d==0),
          # current_offer_rounding on the same two oriented totals
          l<=h-t,u<=j+d,l+r<=x+1,u<=y+a+1,m<=l+u+1,
          z.Implies(uncut,z.And(h==x,j==y,t==r,d==a,m==post)))
    prove("Admission sizeAfter names the actual remaining row",guard,z.And(
          size==x-r+y+a,z.Implies(size==0,post==0),m<=size+2,
          z.Implies(uncut,m==size)))
    # The two ceiling inequalities come from trade_path.cushion at
    # the exact price and the exact rate of this same market.
    by_size,by_two,actual,minimum,units,size,m = z.Ints(
        "by_size by_two post_term minimum post_units size margin_up")
    post_cut = z.Bool("post_cut")
    cached = z.If(units==0,0,z.If(actual+z.If(post_cut,(m+1999999)/2000000,0)>minimum,
                 actual+z.If(post_cut,(m+1999999)/2000000,0),minimum))
    cushion = z.If(uncut,0,by_two+(size+2+1999999)/2000000)
    upper = z.If(size==0,0,z.If(by_size>minimum,by_size,minimum)+cushion)
    point = z.And(words(by_size,by_two,actual,minimum,units,size,m),
            z.Implies(size==0,units==0),m<=size+2,actual<=by_size+by_two,
            z.Implies(uncut,z.And(z.Not(post_cut),m==size,actual==by_size)))
    prove("Admission cached ceiling goes into marginOf",point,cached<=upper)


def item(tag,shared):
    # Instantiate a single two-sided prefix with the actual clip and
    # price arithmetic. The domain contains the conclusions above at
    # the named cuts, not an assumed invariant on this new prefix.
    pool,reward,diff,buy_fee,sell_fee,up,band = z.Ints(
        "pool reward distance buy_fee sell_fee up in_band")
    fees = buy_fee,sell_fee
    end = shared.index("var calc313:u64 = 0")
    charge = fragment(chunk(shared,295,12)+shared[end-8:end],{
        58:up,294:diff,302:buy_fee,308:sell_fee,"step_read_11":reward})
    signed = z.If(up==1,diff,-diff)
    exposure = diff+buy_fee+sell_fee
    pre = [words(pool,reward,diff,buy_fee,sell_fee,up,band),up<=1,band<=1,
           exposure+reward<=MAX]
    entries,checks = [],[charge.ok,charge[312]==reward+buy_fee+sell_fee]
    for i in (0,1):
        def name(k):
            return z.Int(k+str(i))
        here,loss,realized,credit_now,estimate,adds,mm,im,upper_mm,upper_im = (
            name(k) for k in ("here","loss","realized","credit","estimate","adds",
                              "mm","im","upper_mm","upper_im"))
        debt = positive(loss-here)
        cash = here+debt-loss+realized
        lock = "step_read_"+str(31+7*i) if tag==11 else 55+7*i
        clip = fragment(chunk(shared,455+40*i,18),{lock:here,211+i:cash,443+40*i:mm})
        kept,release = clip[457+40*i],clip[458+40*i]
        paid,got = charge[309+i],charge[296-i]
        cost = fees[i]+(-signed if i else signed)
        needs = bit(z.Or(adds>0,z.And(band==0,cost>0)))
        pre += [words(here,loss,realized,credit_now,estimate,adds,mm,im,cash),
                estimate<=realized+credit_now,mm<=CAP,im<=CAP,mm<=upper_mm,im<=upper_im,
                z.Implies(adds==0,fees[i]==0)]
        checks += [clip.ok,paid-got==cost,paid+got==diff+fees[i]]
        entries.append(dict(here=here,loss=loss,debt=debt,kept=kept,release=release,
                     realized=realized,credit=credit_now,estimate=estimate,paid=paid,got=got,
                     mm=mm,im=im,upper_mm=upper_mm,upper_im=upper_im,needs=needs))
    pre.append(sum(x["credit"]+x["realized"] for x in entries)<=
               pool+sum(x["loss"] for x in entries))
    # 23 permutes every column together. In particular Ready for the
    # maker and the taker sees the same two bookings in either order.
    for reverse in range(1+int(tag==23)):
        row = dict(count=ONE,pots=pool,reward=reward,exposure=exposure)
        for i,s in enumerate("TM"):
            row.update({k+s:v for k,v in entries[i^reverse].items()})
        require(set(row)==set(COLUMNS),"unexpected economic column")
        domain = z.And(*pre)
        prove("Admission one physical paired fill "+str((tag,reverse)),domain,
              z.And(*checks,invariant(row)))
        if tag==11:
            # Both orders close and price=0. The split and price
            # projections give adds=diff=0 without a fee budget.
            prove("Admission reducing has no paid, received or needs",z.And(
                  domain,diff==0,z.Int("adds0")==0,z.Int("adds1")==0),z.And(
                  exposure==0,row["needsT"]==0,row["needsM"]==0,
                  *(row[k+s]==0 for k in ("got","paid") for s in "TM")))


def old_rows():
    # First pass over all *other* markets. Absence contributes zero
    # even on one-sided lists. The joint credit inequality is a direct
    # application of credit() to the same old claims and old pot.
    count,has,mm,im,lock,mm0,im0,lock0,free = z.Ints(
        "count here prior_mm prior_im prior_lock mm im lock free")
    fresh = z.And(words(count,has,mm,im,lock,mm0,im0,lock0,free),
            count+has<=8,has<=1,lock<=mm,mm<=count*CAP,im<=count*CAP,
            lock0<=mm0,mm0<=has*CAP,im0<=has*CAP,
            z.Or(free==0,z.And(lock==mm,lock0==mm0)))
    prove("Admission untouched Fresh sum",fresh,z.And(
          lock+lock0<=mm+mm0,mm+mm0<=(count+has)*CAP,im+im0<=(count+has)*CAP,
          z.Or(free==0,lock+lock0==mm+mm0)))
    p,c,x,y,a,b,fill = z.Ints("other_pots total_before prior_t prior_m credit_t credit_m trade")
    credit_dom = z.And(words(p,c,x,y,a,b,fill),x+y<=c,a+b<=p,c+p<=MAX)
    X,Y = x+z.If(fill==0,a,0),y+z.If(fill==0,b,0)
    prove("Admission other tables reserve a single shared pot",credit_dom,
          z.And(words(X,Y),X+Y<=c+z.If(fill==0,p,0)))
    # A stale active market in Fits permits only a mutual close, so
    # every stale fill is also seen in both original tables. A charge
    # on any other fill triggers the Priced premise for that portfolio.
    held,raw,closed,qty,expired,seen = z.Ints("held raw closed fill_qty expired seen")
    old = z.Bool("old_active")
    is_old = z.And(old,raw>0)
    update = bit(z.Or(seen!=0,z.And(old,raw+qty!=0)))
    evidence = z.And(words(held,raw,closed,qty,expired,seen),held<=raw,closed<=held,
            seen==bit(expired>0),z.Implies(z.And(old,qty>0),qty==closed))
    prove("Admission Priced counts the same markets as stale flag",evidence,
          update==bit(expired+bit(is_old)>0))


def ledger(row,reducing):
    # The two pre-state headers are disjoint sub-sums of ONE covered
    # DEX. 'rest' accounts for all unused nonnegative liabilities.
    # Affords uses signed sums, including rebates on a different fill.
    old = prior()
    vault,rest = z.Ints("vault_unscaled remaining_liabilities")
    records = [words(vault,rest,old["other_pots"]),
               old["other_creditT"]+old["other_creditM"]<=old["other_pots"]]
    cash = 0
    for s in "TM":
        x = side(row,s)
        free,lock,mm,im,credit,stale = (old[k+s] for k in
            ("free","other","other_mm","other_im","other_credit","stale"))
        header,places,expired = z.Ints(" ".join(k+s for k in ("header","other_places","expired")))
        cash += free+header
        records += [words(free,header,places,expired,lock,mm,im,credit),
                    header==lock+x["here"],places+row["count"]<=8,
                    mm<=CAP*places,im<=CAP*places,lock<=mm,z.Or(free==0,lock==mm),
                    stale==bit(expired>0),x["debt"]<=free]
        if reducing:
            records.append(x["needs"]==0)
        else:
            cost = x["paid"]-x["got"]
            lost = x["loss"]+cost
            needs = x["needs"]>0
            maintenance = lost+x["upper_mm"]<=free+x["here"]
            initial = lost+im+x["upper_im"]<=free+header+credit+x["estimate"]
            records.append(z.Implies(z.Or(needs,cost>0),
                    z.And(expired==0,lock==mm,maintenance,z.Implies(needs,initial))))
    pots = row["pots"]+row["reward"]
    records += [cash+pots+old["other_pots"]+rest<=vault,
                row["exposure"]==0 if reducing else cash+pots+row["exposure"]<=MAX]
    return z.And(*records),old


def derive_ledger(reducing):
    # Instantiate VaultCovers on the two portfolios and the distinct
    # passed markets. SumsExact is split by the original fill list.
    row = prefix("admission_records")
    obligation,old = ledger(row,reducing)
    vault,rest = z.Ints("vault_unscaled remaining_liabilities")
    case = "at mark" if reducing else "CanTrade"
    domain = [invariant(row),words(vault),row["count"]<=8,rest>=0]
    cash = 0
    # Each untraded market lends at most its own pool plus cross.
    pots,x,y = [z.IntVector(k,16) for k in ("untradedPot","creditT","creditM")]
    for p,t,m in zip(pots,x,y,strict=True):
        domain.extend([t>=0,m>=0,t+m<=p])
    domain.extend([old["other_pots"]==z.Sum(pots),
                   old["other_creditT"]==z.Sum(x),old["other_creditM"]==z.Sum(y)])
    for s in "TM":
        f = side(row,s)
        free = old["free"+s]
        # Traded and absent slots contribute zero to all three other
        # columns. New positions count toward EightPlaces before booking.
        other,locked,mm,im,here = [z.IntVector(k+s,8) for k in
                                    ("otherSlot","lockPart","mmPart","imPart","tradedLock")]
        header,n,expired = z.Ints(" ".join(k+s for k in ("header","other_places","expired")))
        domain += [words(free,header),n==z.Sum(other),n+row["count"]<=8,
            header==z.Sum(locked)+z.Sum(here),f["here"]==z.Sum(here),
            old["other"+s]==z.Sum(locked),old["other_mm"+s]==z.Sum(mm),
            old["other_im"+s]==z.Sum(im),words(expired),
            old["stale"+s]==bit(expired!=0),f["debt"]<=free]
        cash += free+header
        for a,l,m,i,h in zip(other,locked,mm,im,here,strict=True):
            domain += [0<=a,a<=1,h>=0,h<=MAX*(1-a),0<=l,l<=m,m<=CAP*a,
                       0<=i,i<=CAP*a,z.Implies(free!=0,l==m)]
        if reducing:
            domain.extend([f["needs"]==0,f["paid"]==0,f["got"]==0])
        else:
            need = f["needs"]>0
            cost = f["paid"]-f["got"]
            # Apply Affords only once, with total signed cost.
            loss = f["loss"]+cost
            domain += [z.Implies(z.Or(need,cost>0),z.And(
                expired==0,*(l==m for l,m in zip(locked,mm,strict=True)),
                loss+f["upper_mm"]<=free+z.Sum(here),
                z.Implies(need,loss+z.Sum(im)+f["upper_im"]<=
                          free+header+old["other_credit"+s]+f["estimate"])))]
    money = cash+row["pots"]+row["reward"]
    domain += [money+z.Sum(pots)+rest<=vault,
               row["exposure"]==0 if reducing else money+row["exposure"]<2**64]
    prove("Admission both SumsExact and one VaultCovers imply the ledger "+case,
          z.And(*domain),obligation,timeout_ms=60_000)


def totals(before,after):
    return {k:before[k]+after[k] for k in COLUMNS}


def counters(row,old):
    return packed(row["needsT"],row["needsM"],old["staleT"],old["staleM"])


def operands(row,old):
    env = {"st_counts":counters(row,old)}
    for s in "TM":
        env["st_cred"+s] = row["credit"+s]+old["other_credit"+s]
        env.update({"st_"+k+s:row[col+s] for k,col in zip("dfgp",NAMES,strict=True)})
    return env


def carry(tag,lines):
    # A prefix may be unprofitable even when the full trade is
    # affordable. Never require Affords on a proper prefix.
    head,part,tail = (prefix(k) for k in ("head","part","tail"))
    now = totals(head,part)
    all_rows = totals(now,tail)
    empty = dict.fromkeys(COLUMNS,ZERO)
    prove("Admission initial paired prefix",z.BoolVal(True),invariant(empty))
    induction = z.And(invariant(head),invariant(part),invariant(tail),part["count"]==1)
    prove("Admission append and untouched suffix",induction,z.And(
          invariant(now),invariant(all_rows)))
    old = prior()
    start = 2772+545*int(tag==23)
    regs = ((123,458,296,309,175,498,295,310,535,543,504,511) if tag==11 else
            (549,550,551,552,565,566,567,568,595,603,556,571))
    changes = [part[k+s] for s in "TM" for k in NAMES]+[part["creditT"],part["creditM"]]
    t,m = z.Ints("needs_code_t needs_code_m")
    env = {**operands(head,old),**dict(zip(regs,changes+[t,m],strict=True))}
    p = fragment(lines[start:start+40],env)
    want = operands(now,old)
    for reduce in ((False,True) if tag==11 else (False,)):
        label = str(tag)+(" reduce" if reduce else " trade")
        records,_ = ledger(all_rows,reduce)
        # These are consequences of the complete instruction only.
        # Neither prefix was assigned a second copy of the old pots.
        before = z.And(induction,records)
        prove("Admission any enabled fill has collection room "+label,before,z.And(
              ready(now,old,reduce),capacity(now,old),
              part["pots"]+part["lossT"]+part["lossM"]<=MAX,
              part["reward"]+part["exposure"]<=MAX))
        # The single-fill stage uses just Ready, old cash and the
        # two incoming locks for admission of its own arithmetic.
        stage = z.And(invariant(head),invariant(part),part["count"]==1,
                ready(now,old,reduce),words(t,m),part["needsT"]==bit(t>0),
                part["needsM"]==bit(m>0))
        matches = [p[reg+60*int(tag==23)]==want[key] for reg,key in zip(
                   (544,545,546,547,552,553,554,555,556,557,551),
                   ("st_dT","st_fT","st_gT","st_pT","st_dM","st_fM","st_gM",
                    "st_pM","st_credT","st_credM","st_counts"),strict=True)]
        prove("Admission actual paired economic carry "+label,stage,
              z.And(p.ok,*p.flags,words(*env.values()),*matches))


def opening(tag,shared,lines):
    mark,status = z.Ints("mark status")
    check = fragment(chunk(lines,15,10),{3:status,"step_read_13":mark})
    prove("Admission Fits active or winddown",z.And(
          words(mark,status),mark>0,status<=1),z.And(check.ok,*check.flags))
    # All other first-stage order guards use the order projections:
    # direct flags of 11 or the same post-CPI answer for 23. The
    # shared conversion is floor(raw*C/U), with a shortcut if C=U.
    x,c,u,n = z.Reals("held_units oi raw contracts")
    prove("Admission each checked opposing quantity",z.And(
          0<=x,x<=u,0<=c,c<u,u<=10**16,0<=n,n*u<=x*c),
          z.And(u>0,n<=c,n<=x,x*c<2**128),"QF_NRA")
    a,b,price = z.Reals("added post_oi price")
    prove("Admission notional before each fee",z.And(
          0<=a,a<=b,price>=0,b*price<=10**23),a*price<=10**23,"QF_NRA")
    product,fee_product,diff = z.Ints("value_product fee_product difference_product")
    fee_base = (product+999999)/10**6
    prove("Admission intermediate rounded amounts",z.And(
          0<=product,product<=10**23,0<=fee_product,fee_product<=fee_base*10000,
          0<=diff,(diff+999999)/10**6<=MAX),z.And(
          words(fee_base,(fee_product+9999)/10000,(diff+999999)/10**6),
          product+999999<2**128,fee_product+9999<2**128,diff+999999<2**128))
    # Both parties must have a positive opposing count on a reduction.
    # Even activeLegs == MAX admits that branch without a growth bound.
    old,a,b,l,r = z.Ints("active old_a old_b post_a post_b")
    count = bit(a>0)+bit(b>0)
    domain = z.And(words(old,a,b,l,r),count<=old,
                   z.Or(old<=2**62,z.And(tag==11,a>0,b>0)))
    p = fragment(chunk(shared,398,20)+chunk(shared,407,6)+chunk(shared,412,14),
                 {76:a,77:b,406:bit(l==0),411:bit(r==0),"step_read_10":old})
    prove("Admission active-leg count "+str(tag),domain,z.And(
          p.ok,p[401]==count,p[414]==old-count+bit(l>0)+bit(r>0)))


def reserve():
    # Before interpreting either booking, project an arbitrary market
    # out of the nonnegative sums of the *input* list. No result or
    # invariant of the current fill or any future fill occurs here.
    vault,others,rest,extra,exposure,reward,pool = z.Ints(
        "tokens other_claims other_trades other_exposures exposure reward pool")
    free,h,lock,loss,debt_others = (z.IntVector(k,2) for k in
                          ("free","header","here","loss","other_debts"))
    debt = [positive(a-b) for a,b in zip(loss,lock,strict=True)]
    cash = sum(free)+sum(h)
    valid = z.And(words(vault,*free,*h,*lock,*loss),pool>=0,reward>=0,
          others>=0,rest>=0,extra>=0,exposure>=0,
          cash+pool+reward+rest+others<=vault,
          z.Or(exposure==0,cash+pool+reward+rest+exposure+extra<=MAX),
          *(z.And(lock[i]<=h[i],debt_others[i]>=0,
                  debt[i]+debt_others[i]<=free[i]) for i in (0,1)))
    prove("Admission reserve before any fill",valid,z.And(
          words(pool,reward,exposure),exposure+reward<=MAX,
          sum(free)+sum(lock)+pool<=MAX,*(debt[i]<=free[i] for i in (0,1)),
          pool+sum(loss)<=MAX,pool+sum(lock)+sum(debt)<=MAX))


def rescan(tag,t,lines):
    e = Edges(tag,t)
    amount,old,i = z.Ints("insert before visited")
    prove("Admission sum of at most eight positions",z.And(
          0<=i,i<8,0<=old,old<=i*CAP,0<=amount,amount<=CAP),
          z.And(old<=MAX-amount,old+amount<=(i+1)*CAP))
    checked = []
    for role in (0,1):
        for col in range(3):
            key = f"finish{role}sum{col}"
            for j in range(8):
                step = e.one("set",key,(j,))
                part = e.one("let",f"finish{role}part{col}",(j,)).value
                guard = e.guards[step.line-1,(j,)]
                same(step.value,step.before+part,"sum of this role's physical rows")
                same(guard.value,step.before<=z.IntVal(MAX)-part,"rescan operands")
                checked.append(guard.line)
    return checked


class Cut:
    """Simultaneous substitution at previously proved trace operands.

    Stop descent at these exact ASTs. A guard reaching any other
    symbolic input, table, or unrecognized carry fails closed.
    """
    def __init__(self):
        self.values = {}
        self.used = set()

    def bind(self,actual,symbol):
        key = actual.get_id()
        require(key not in self.values,"overlapping admission cut")
        self.values[key] = symbol

    def read(self,term,depth=0):
        key = term.get_id()
        if key in self.values:
            self.used.add(key)
            return self.values[key]
        require(depth<48,"unbound decision dependency")
        if z.is_int_value(term) or z.is_true(term) or z.is_false(term):
            return term
        require(z.is_app(term) and term.num_args()>0 and not z.is_array(term),
                "decision outside linked operands")
        return term.decl()(*(self.read(child,depth+1) for child in term.children()))


def finish(tag,t,lines,reduce):
    # Evaluate the actual final guards in the typed trace. The only
    # substitutions are the already proved carries, header totals,
    # remaining cash and the packed counters of the two portfolios.
    label = str(tag)+(" reduction" if reduce else " canTrade")
    row = prefix("full")
    records,old = ledger(row,reduce)
    domain = z.And(invariant(row),records)
    prove("Admission full ledger projects to both roles "+label,domain,z.And(
          ready(row,old,reduce),capacity(row,old),True if reduce else affords(row,old)))
    first = lines.index("require input_capT >= st_dT else 107")+1
    after = lines.index("let finishcalc41:u64 = finishstate4 % 65536")+1
    e = Edges(tag,t)
    carry = operands(row,old)
    pay = Cut()
    for i,s in enumerate("TM"):
        pay.bind(t.initial[("bid","ask")[i]+".cash"],old["free"+s])
        for k in "dfgp":
            name = "st_"+k+s
            pay.bind(t.env[name],carry[name])
    cash_guards = [e.guards[k,()] for k in range(first,first+16,2)]
    payment = [pay.read(g.value) for g in cash_guards]
    cash = [pay.read(e.one("let","finishcalc"+str(i)).value) for i in (4,8)]
    require(pay.used==set(pay.values),"unused cash input")
    end = Cut()
    end.bind(t.env["finishstate4"],carry["st_counts"])
    conditions = [*payment,words(*carry.values(),*cash)]
    for i,s in enumerate("TM"):
        x = side(row,s)
        extra = least(cash[i],x["mm"]-x["kept"])
        final = cash[i]-extra
        locked = old["other"+s]+x["kept"]+extra
        maintenance = old["other_mm"+s]+x["mm"]
        initial = old["other_im"+s]+x["im"]
        paid,got = x["paid"],x["got"]
        credit_now = carry["st_cred"+s]
        need = x["needs"]>0
        conditions += [words(final,locked,maintenance,initial,final+locked),
              cash[i]+x["kept"]+x["loss"]+paid==old["free"+s]+x["here"]+x["realized"]+got,
              locked<=maintenance,z.Implies(z.Or(need,paid>got),
                        z.And(old["stale"+s]==0,locked==maintenance)),
              z.Implies(need,initial<=final+locked+credit_now)]
        for j,v in ((1+5*i,final),(2+5*i,got),(3+5*i,paid),(10+i,credit_now)):
            end.bind(t.env["finishstate"+str(j)],v)
        for j,v in enumerate((locked,maintenance,initial)):
            end.bind(t.env[f"finish{i}sum{j}"],v)
    # Reduced at mark, this uses only the vault and Ready. On normal
    # calls initial credit never enters the maintenance inequality.
    prove("Admission actual cash and shared rescan "+label,domain,z.And(*conditions))
    final_guards = [g for (line,loops),g in e.guards.items() if line>=after and not loops]
    require(len(final_guards)==8 and all(z.is_true(g.path) for g in final_guards+cash_guards),
            "unexpected final guard scope")
    tests = [end.read(g.value) for g in final_guards]
    require(end.used==set(end.values),"unused finish input")
    prove("Admission typed final gates "+label,z.And(domain,*conditions),z.And(*tests))
    return [g.line for g in cash_guards+final_guards]


def verify(tag,t,source):
    require(tag in (11,23) and t.group_size==16 and
            sha256(source.encode()).hexdigest()==PINS[tag][1],"trade admission binding")
    shape(tag,source)
    raw = [line.strip() for line in source.splitlines()]
    lines = [line.replace("step_fn2_calc","calc") for line in raw]
    shared = common(tag,lines)
    trace,instances = trace_links(tag,t,raw)
    opening(tag,shared,lines)
    reserve()
    bookings(tag,shared)
    receipts(tag,shared)
    credit()
    payments(shared)
    margin_cut()
    item(tag,shared)
    old_rows()
    derive_ledger(False)
    if tag==11:
        derive_ledger(True)
    carry(tag,lines)
    instances += rescan(tag,t,raw)
    close = finish(tag,t,raw,False)
    if tag==11:
        require(close==finish(tag,t,raw,True),"different reduction finish")
    instances += close
    return dict(targets=list(LABELS[tag]),scope=__doc__,trace=trace,
                sites=sorted(set(instances)),instances=len(instances),formal_equivalence=False)
