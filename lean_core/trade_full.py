"""Economic premises of the sufficient 11 and 23 OfferCall directions.

Build the two projections from the input words and selected positions.
Require equality with the operands used in trade_join, at every visit.
Use the scalar division, conversion, arithmetic and Sane/Vault lemmas in
current_trade_admission, current_offer_index and the companion checks.
There is no success bit or post-call admissibility predicate as input.
"""
import z3 as z

from backing_invariants import MAX, prove, require
from current_offer_state import roles, same
from current_trade_admission import ledger, totals
from current_trade_path import COLUMNS, affords, bit, invariant, prefix, ready
from trade_join import (EMPTY, ONE, TOP, ZERO, Z, instantiate, minus,
                        plus, schema, selected, smaller)

WORD = Z(1<<64)
INDEX = Z(10**10)
SCALE = Z(10**6)
BPS = Z(10000)


def ceil_ratio(a,b,c):
    return (a*b+(c-ONE))/c


def stock(pool,cross,lent,rate):
    joint = plus(cross,smaller(lent,minus(TOP,cross)))
    cap = joint*rate/BPS
    available = z.If(lent<=cap,minus(cap,lent),ZERO)
    return pool+smaller(cross,available)


def share(disabled,amount,due,gain):
    skip = bit(disabled+bit(due==ZERO)>ZERO)
    numerator = gain*smaller(amount,due)
    quotient = z.If(due<=numerator/WORD,TOP,numerator/due)
    return z.If(skip==ONE,ZERO,quotient)


def scanned(e,i):
    pos = (i,)
    def read(k):
        return e.one("let","read_"+str(k),pos).value
    for k,field in enumerate(("realizedPool","insurance","totalPosPnl","insFronted"),9):
        same(read(k),e.trace.initial[f"market[{i}]."+field],"scan input "+field)
    rate,status = read(17)/Z(2**48),(read(17)/Z(2**32))%Z(256)
    amount = stock(read(9),read(10),read(12),rate)
    same(e.one("let","fn2_calc171",pos).value,amount,"original funds")
    other = z.And(i<e.trace.length,e.one("let","arg0",pos).value==ZERO)
    for j in (0,1):
        event = e.one("set","read_"+str(23+7*j),pos)
        same(event.before,ZERO,"no original gain on a miss")
        gain = z.If(event.path.arg(1),event.value,ZERO)
        term = share(bit(status!=ZERO),amount,read(11),gain)
        step = e.one("let","fn2_calc"+str(192+j),pos)
        same(step.path,other,"untraded market")
        same(step.value.arg(1),term,"other credit on this selected old gain")


def move(raw,old,current):
    # Quotient saturation and the low-word test for the negative side
    # are the exact operations discharged by current_offer_index.
    rising = raw*z.If(old<=current,minus(current,old),ZERO)
    falling = raw*z.If(current<=old,minus(old,current),ZERO)
    def floor(product):
        return z.If(INDEX<=product/WORD,TOP,product/INDEX)
    a,b = floor(rising),floor(falling)
    exact = bit(b==TOP)+bit((b*INDEX)%WORD==falling%WORD)
    return a,z.If(exact>ZERO,b,plus(b,ONE))


def booking(owed,gain,rise,fall):
    remaining = minus(TOP,z.If(owed<=gain,gain,owed))
    added = smaller(rise,remaining)
    prior = plus(gain,added)
    offset = smaller(fall,prior)
    return plus(owed,added)-offset,minus(prior,offset),minus(fall,offset)


def receipt(pool,cross,lent,amount):
    repay = smaller(amount,lent)
    return pool+minus(amount,repay),cross+repay,minus(lent,repay)


def margin(raw,oi,basis,mark,bps,minimum):
    no_cut = bit(basis<=oi)
    height = z.If(no_cut==ONE,raw,ceil_ratio(raw,oi,basis))
    base = ceil_ratio(ceil_ratio(height,mark,SCALE),bps,BPS)
    skip = bit(no_cut+bit(height==ZERO)>ZERO)
    extra = z.If(skip==ONE,ZERO,plus(minus(height,ONE)/Z(2000000),ONE))
    total = base+extra
    return z.If(bit(raw==ZERO)==ONE,ZERO,z.If(total<=minimum,minimum,total))


def conversions(alt,qty,holdings,read,posted):
    # Contracts on the opposing sides, before taking either one.
    def count(raw,oi,basis):
        shortcut = basis<=oi
        if not alt:
            shortcut = bit(shortcut)==ONE
        return z.If(shortcut,raw,raw*oi/basis)
    (buyer_l,buyer_s),(seller_l,seller_s) = holdings
    short = count(buyer_s,read(4),read(5))
    long = count(seller_l,read(1),read(2))
    order = bit(short<=long)==ONE
    closed = smaller(qty,z.If(order,short,long))
    rest = minus(qty,closed)
    passed = smaller(rest,minus(z.If(order,long,short),closed))
    opened = minus(rest,passed)
    which = bit(closed<long)
    take,issue,added = [],[],[]
    for j,(side,raw,exit_contracts,k) in enumerate((
            ("Long",seller_l,long,1),("Short",buyer_s,short,4))):
        oi,basis = read(k),read(k+1)
        retire = plus(closed,z.If(bit(Z(j)==which)==ONE,ZERO,passed))
        add = plus(opened,z.If(bit(Z(1-j)==which)==ONE,passed,ZERO))
        whole = bit(add==ZERO)+bit(basis==oi)
        units = z.If(whole>ZERO,add,add*basis/oi)
        # A complete close retires every remaining raw unit, including
        # any units whose conversion would round down to zero.
        taken = z.If(retire==exit_contracts,raw,ceil_ratio(retire,basis,oi))
        same(posted("oi"+side),minus(oi,retire)+add,"open interest "+side)
        same(posted("rawBasis"+side),minus(basis,taken)+units,"basis "+side)
        take.append(taken)
        issue.append(units)
        added.append(add)
    return added,((plus(buyer_l,issue[0]),minus(buyer_s,take[1])),
                  (minus(seller_l,take[0]),plus(seller_s,issue[1])))


def watched_rule(tag):
    """Specialize the same watched-group transfer at every typed pair.

    Do not assume that the second trader books at the first trader's
    denominator or that bookedBy is the actual payment. The rule below
    is uniform in the two nonnegative charges computed on the initial
    book. In particular it applies if an entry index is retained.
    """
    from pathlib import Path
    from backing_invariants import least, words
    from current_backed import sub
    from current_history_terms import branch

    debt,l,r,rise_a,fall_a,rise_b,fall_b,amount,disabled = z.Ints(
        "incoming left right rise_a fall_a rise_b fall_b available disabled")
    address,owner = z.Ints("observed_market_key observed_market_owner")
    args = [debt,l,r,rise_a,fall_a,rise_b,fall_b,amount,disabled,address,owner]
    x,y = z.Bools("selected_first selected_second")
    other,spare = z.Ints("unchanged_members unselected_other")
    def pick(a,b):
        return z.If(x,a,0)+z.If(y,b,0)
    once,a,_ = booking(debt,l,rise_a,fall_a)
    both,b,_ = booking(once,r,rise_b,fall_b)
    paid = z.If(disabled==ONE,ZERO,z.If(both<=amount,a+b,ZERO))
    d = both-paid
    left = smaller(a,ZERO+paid)
    next_l,next_r = minus(a,left),minus(b,minus(ZERO+paid,left))
    group = other+pick(l,r)
    following = other+pick(next_l,next_r)
    # The observer record is owned. These are the two typed pubkeys
    # on this market from the loader, independent of all money fields.
    scope = z.And(words(*args[:-2]),0<=address,address<2**256,0<=owner,owner<2**256,
                  other>=0,spare>=0,l+r+other+spare<=debt)
    delta = z.And(words(d,next_l,next_r),debt+next_l+next_r==d+l+r)
    prove("Typed pair conserves the unvisited book "+str(tag),scope,delta,timeout_ms=60000)
    rule = branch(Path(__file__).parent,"history_members",
        {"balances.key":address,"balances.owner":owner,"balances.limit":debt,"balances.total":l+r+other+spare,
         "balances.selected":group,"removed":l+r,"added":next_l+next_r,
         "pick_old":pick(l,r),"pick_new":pick(next_l,next_r),"next_limit":d},
        {"balances.limit":d,"balances.total":next_l+next_r+other+spare,
         "balances.selected":following})
    prove("Typed pair to history_members "+str(tag),z.And(scope,delta),rule,
          timeout_ms=60000)
    # The payment block in current_tallied_chain proves this alternative
    # over the receipts, payment and loan, for the same two orientations.
    start,end,u,v = z.Ints("original_funds final_funds booked_a booked_b")
    condition = z.And(start>=0,end>=0,z.Or(end>=start,d<=end),u>=0,v>=0)
    charge = pick(sub(l,u)+sub(u,next_l),sub(r,v)+sub(v,next_r))
    backed = least(start,group)<=least(end,following)+charge
    prove("Typed pair watched payment "+str(tag),z.And(scope,delta,rule,condition),
          backed,timeout_ms=60000)
    def apply(data,outputs):
        substitutions = list(zip(args,data,strict=True))
        for expr,value in zip((d,next_l,next_r),outputs,strict=True):
            same(z.substitute(expr,*substitutions),value,"typed history reads published debt and gains")
        # Bind the proof conclusion to precisely the two physical stores.
        new_l,new_r = outputs[1:]
        actual = least(start,other+pick(data[1],data[2]))<=least(end,other+pick(new_l,new_r))+pick(
            sub(data[1],u)+sub(u,new_l),sub(data[2],v)+sub(v,new_r))
        same(z.substitute(backed,*substitutions),actual,"typed watched post-state")
    return apply


def rebuild(e,i,apply):
    # Replay the economic projections, including both directions of
    # the returned fill.  Never use a freely chosen price or quantity
    # for the matcher and never debit a second copy of the market.
    pos = (i,)
    wire = e.one("let","arg0",pos).value
    gate = z.And(i<e.trace.length,wire!=ZERO)
    alt = e.tag==23
    shift = 29*int(alt)
    def arg(name):
        return e.get("let",name,pos)[-1].value
    def read(k):
        return arg("step_read_"+str(k))
    def calc(k):
        return arg("step_fn2_calc"+str(k+shift))
    def posted(name):
        return e.one("set",f"market[{i}]."+name,pos).value
    def pick(k):
        return e.get("set","step_fn2_calc"+str(k+shift),pos)[0].value
    same(arg("leg_qty"),wire,"first and second pass quantity")
    qty = arg("quote_size") if alt else wire
    px = arg("quote_price" if alt else "leg_price")
    mark = read(13)
    price = z.If(px!=ZERO,px,mark)
    up,down = bit(mark<=price),bit(price<=mark)
    distance = plus(z.If(up==ONE,minus(price,mark),ZERO),
                    z.If(down==ONE,minus(mark,price),ZERO))
    diff = ceil_ratio(qty,distance,SCALE)
    same(calc(294),diff,"difference on the actual price and quantity")
    band = bit(distance<=mark*minus(read(14),read(15))/BPS)
    same(calc(501).arg(0),band,"outside test uses the same price")
    pool,cross,owed,lent = [read(n) for n in (6,7,8,9)]
    values = dict(diff=diff,up=up,band=band,pool=pool,cross=cross,reward=read(11))
    if alt:
        values["direction"] = bit(bit(arg("leg_buys")!=ZERO)==ONE)
    def orient(a,b):
        return z.If(bit(values["direction"]!=ZERO)==ONE,a,b) if alt else a
    def old(k,j):
        return orient(read(k+7*j),read(k+7*(1-j)))
    def units(j,code):
        return z.If((read(25+7*j)/Z(256))%Z(256)!=Z(code),ZERO,read(26+7*j))
    holdings = [tuple(orient(units(j,c),units(1-j,c)) for c in (1,2)) for j in (0,1)]
    adds,changed = conversions(alt,qty,holdings,read,posted)
    motion = []
    gains = []
    for j,s in enumerate("TM"):
        longs,shorts = holdings[j]
        index = z.If(longs!=ZERO,read(0),read(3))
        rise,fall = move(plus(longs,shorts),old(27,j),index)
        motion.extend([rise,fall])
        same(pick(106+52*j),rise,"rounded positive index result "+s)
        same(pick(109+52*j),fall,"rounded negative index result "+s)
        owed,gain,loss = booking(owed,old(28,j),rise,fall)
        same(calc(114+52*j),owed,"booked denominator "+s)
        same(pick(112+52*j),loss,"booked loss "+s)
        gains.append(gain)
        values["loss"+s] = loss
        values["here"+s] = read(31+7*j)
        used = smaller(loss,old(31,j))
        pool,cross,lent = receipt(pool,cross,lent,used)
        pool,cross,lent = receipt(pool,cross,lent,minus(loss,used))
        same(calc(128+52*j),pool,"cash receipts "+s)
        same(calc(126+52*j),cross,"buffer receipts "+s)

    rate,status = read(17)/Z(2**48),(read(17)/Z(2**32))%Z(256)
    amount = stock(pool,cross,lent,rate)
    same(calc(194),amount,"funds before actual payment")
    off = bit(bit(status==ZERO)==ZERO)
    paid = z.If(off==ONE,ZERO,z.If(owed<=amount,gains[0]+gains[1],ZERO))
    from_pool = smaller(paid,pool)
    from_cross = minus(paid,from_pool)
    pool,cross,lent = minus(pool,from_pool),cross-from_cross,plus(lent,from_cross)
    due = owed-paid
    for k,v in (("realizedPool",pool),("insurance",cross),
                ("insFronted",lent),("totalPosPnl",due)):
        same(posted(k),v,"market after both bookings "+k)
    post = stock(pool,cross,lent,rate)
    first = smaller(gains[0],ZERO+paid)
    values["realizedT"],values["realizedM"] = first,minus(ZERO+paid,first)
    unpaid = [minus(gains[j],values["realized"+s]) for j,s in enumerate("TM")]
    market = e.trace.initial
    apply([read(8),old(28,0),old(28,1),*motion,amount,off,
           market[f"market[{i}].key"],market[f"market[{i}].owner"]],
          [posted("totalPosPnl"),*unpaid])
    raw_sides = []
    for j,s in enumerate("TM"):
        role = roles(e.tag)[j]
        gain = orient(unpaid[j],unpaid[1-j])
        same(e.writes[role][12*i+8].value,gain,"unpaid gain on selected row")
        values["credit"+s] = share(off,post,due,gain)
        # The same added contracts go into the two-ceiling fee and
        # the NeedsInitial flag. The same updated positions determine
        # the side, units and cached margins.
        added = adds[j]
        values["adds"+s] = added
        values["fee"+s] = ceil_ratio(ceil_ratio(added,mark,SCALE),read(18),BPS)
        same(calc(302+6*j),values["fee"+s],"charge on the actual addition")
        long,short = changed[j]
        for n,v in enumerate((long,short)):
            e.local(pos,shift+403+5*j+n,v,gate)
        raw_sides.append((long,short))
        raw = plus(long,short)
        long_side = bit(long!=ZERO)==ONE
        oi = z.If(long_side,posted("oiLong"),posted("oiShort"))
        basis = z.If(long_side,posted("rawBasisLong"),posted("rawBasisShort"))
        for k,rate in (("mm",15),("im",14)):
            values[k+s] = margin(raw,oi,basis,mark,read(rate),read(16))
    same(posted("rewardAccrued"),read(11)+(values["feeT"]+values["feeM"]),
         "both fees follow the same market")
    for j,role in enumerate(roles(e.tag)):
        raw = plus(*(orient(raw_sides[j][k],raw_sides[1-j][k]) for k in (0,1)))
        same(e.writes[role][12*i+6].value,raw,"margin uses the two posted raw sides")
    from current_trade_forecast import forecast
    budget = forecast(e,i,read,qty,holdings,gains,orient)
    return gate,values,budget


def projected(row,old,reducing):
    # Both portfolios and the distinct markets are one subsum of the
    # covered DEX. Only the non-reducing direction uses CanTrade.
    return z.And(invariant(row),ready(row,old,reducing),
                 True if reducing else affords(row,old))


def witnesses(row,old):
    # Existential resources in the intermediate ledger are ceilings.
    # Weaken each to its largest permitted value, eliminating all
    # references to the distribution of money outside this invocation.
    env = {z.Int("vault_unscaled"):TOP,z.Int("remaining_liabilities"):ZERO}
    for s in "TM":
        env[z.Int("header"+s)] = old["other"+s]+row["here"+s]
        env[z.Int("other_places"+s)] = Z(8)-row["count"]
        env[z.Int("expired"+s)] = old["stale"+s]
    return list(env.items())


def bind(e,full,base,model=None):
    # Reconstruct each operand independently of the carries and header
    # tests.  No calling program equality on an abstract amount suffices.
    x,item,_ = model if model is not None else schema(e.tag)
    apply = watched_rule(e.tag)
    actual = EMPTY
    forecast = EMPTY
    for i in range(16):
        scanned(e,i)
        gate,leaves,budget = rebuild(e,i,apply)
        require(set(x)==set(leaves),"not every economic leaf was reconstructed")
        current = {k:instantiate(v,x,leaves) for k,v in item.items()}
        for k in ("mm","im","kept"):
            for j,s in enumerate("TM"):
                offset = {"mm":9,"im":10,"kept":11}[k]
                same(e.writes[roles(e.tag)[j]][12*i+offset].value,current[k+s],
                     ("trade word",e.tag,i,k,s))
        actual = totals(actual,selected(gate,current))
        forecast = totals(forecast,selected(gate,current|budget))
    for key in COLUMNS:
        same(actual[key],full[key],"full reconstructed column "+key)
    for reducing in ((False,True) if e.tag==11 else (False,)):
        row = prefix("bound_economics")
        records,old = ledger(row,reducing)
        goal = projected(row,old,reducing)
        names = str((e.tag,reducing))
        prove("Trade ledger projects to actual premise columns "+names,
              z.And(invariant(row),records),goal)
        prove("Trade projected premises supply all ledger witnesses "+names,
              goal,z.substitute(records,*witnesses(row,old)))
        same(instantiate(goal,row|old,full|base),projected(actual,base,reducing),
             "independent instantiation of economic premises")
    return forecast
