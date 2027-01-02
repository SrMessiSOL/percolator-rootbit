"""NoRugText.GainsStayBacked under the current_lending visit model.

Assume Sane's unique positions and aggregate bound for arbitrary distinct
portfolios. For 10 and 12 use the walk's disjoint stable lookups, exact
position-unit products and successful checked scalar operations. Derive the booked
claim, its residual, and the subset inequality at the generated stores.
Unvisited positions are unchanged. Trades use the aggregate after booking
and its coverage of distinct unpaid gains. All visits use the exact front
ceiling, stable rate, isolated markets and continuous unresolved identity.
These conditional induction steps do not establish Reached or EntryStep.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from rootbit_observations import observations
from source_payout import Payout, specification
from source_walk_close import Fragment
from current_walk import writes


def sub(a,b):
    return z.If(a>b,a-b,0)


def funds(pool,cross,lent,cap):
    return pool+least(cross,sub(cap,lent))


def rounded_result(lines,key):
    """Bridge the two product cuts to the signed truncated resultOf."""
    entry,idx = z.Ints("old_index new_index")
    diffs = Fragment(lines[129:145]+lines[159:175],{3:entry,25:idx})
    prove("Gains index deltas "+key,words(entry,idx),z.And(
          diffs.ok,diffs[44]==sub(idx,entry),diffs[52]==sub(entry,idx)))
    raw,d,u = z.Reals("raw change up")
    prove("Gains signed products "+key,z.And(
          raw>=0,raw<=MAX,d>=0,d<=MAX,u>=0,u<=MAX,z.Or(d==0,u==0)),
          z.And(raw*d<=MAX**2,raw*u<=MAX**2,z.Or(raw*d==0,raw*u==0),
                raw*(u-d)==raw*u-raw*d),"QF_NRA")
    up,down = z.Ints("up_product down_product")
    scale = 10**10
    for n,product,span,count,post,expected in (
          (44,up,lines[145:159],2,49,up/scale),
          (52,down,lines[175:216],3,65,(down+scale-1)/scale)):
        term = f"u128(calc2) * u128(calc{n})"
        require(sum(line.count(term) for line in span)==count,"gain price product")
        calc = Fragment([line.replace(term,"u128(product)") for line in span],
                        {"product":product})
        prove("Gains product rounding "+key+" "+str(n),
              z.And(product>=0,product<=MAX**2),
              z.And(calc.ok,calc[post]==least(expected,MAX)))
    rise,fall = least(up/scale,MAX),least((down+scale-1)/scale,MAX)
    owed = z.Int("owed")
    value = (up-down)/scale
    result = z.If(value< -MAX,-MAX,least(value,MAX-owed))
    prove("Gains signed quotient and clip "+key,
          z.And(words(owed),up>=0,down>=0,z.Or(up==0,down==0)),
          z.And(z.Or(rise==0,fall==0),least(rise,MAX-owed)-fall==result))


def booking(lines,key):
    """Current price result at the walk's rounded rise/fall cut."""
    require(lines[47:52]==[
        "let calc1:u64 = load8(portfolio, base + 1)",
        "let calc2:u64 = load64(portfolio, base + 48)",
        "let calc3:u64 = load64(portfolio, base + 56)",
        "let calc4:u64 = load64(portfolio, base + 64)",
        "let calc5:u64 = load64(portfolio, base + 88)"] and
        lines[57:59]==["let calc8:u64 = market.short_k","let calc9:u64 = market.long_k"]
        and lines[109]=="let calc34:u64 = market.gains","gain input rows "+key)
    side,raw,old,long,short = z.Ints("side units old_index long_index short_index")
    index = Fragment(lines[52:56]+lines[59:63]+lines[87:95],{1:side,3:old,8:short,9:long})
    chosen = z.If(side==0,old,z.If(side==1,long,short))
    prove("Gains settlement index "+key,words(side,old,long,short),
          z.And(index.ok,index[25]==chosen))
    # No surviving row with unchanged entryK can have a new price
    # result. Execute even the wide part at that equality.
    same = Fragment(lines[129:216],{2:raw,3:old,25:old})
    prove("Gains same entryK "+key,words(raw,old),
          z.And(same.ok,*same.flags,same[49]==0,same[65]==0))

    prior,owed,rise,fall,lock = z.Ints("prior owed rise fall lock")
    book = Fragment(lines[216:282]+lines[308:332],
                    {49:rise,65:fall,4:prior,34:owed,5:lock})
    domain = z.And(words(prior,owed,rise,fall,lock),prior<=owed,z.Or(rise==0,fall==0))
    # Negative results use a ceiling of the magnitude (floor of the
    # signed quotient). Gains are clipped to the aggregate's headroom.
    signed = prior+least(rise,MAX-owed)-fall
    gain = sub(signed,0)
    prove("Gains booked and aggregate "+key,domain,z.And(
        book.ok,*book.flags,book[86]==gain,book[78]==owed-prior+gain,
        book[86]<=book[78],z.Implies(gain>0,book[88]==0),
        z.Implies(z.And(rise==0,fall==0),gain==prior)))
    # Collection from the original lock can only increase funds.
    pool,cross,lent,used,cap = z.Ints("pool cross lent used cap")
    take = Fragment(lines[282:308],{32:pool,33:cross,35:lent,76:used})
    prove("Gains collection cannot reduce funds "+key,
          z.And(words(pool,cross,lent,used,cap),take.ok),
          z.And(*take.flags,take[81]+take[84]==cross+lent,
                funds(take[83],take[81],take[84],cap)>=funds(pool,cross,lent,cap)))


def walk_stores(lines,tag):
    """From the payment point through the branch joins and actual writes."""
    key = str(tag)
    delta = 4 if tag==10 else 0
    debt,free,spare,mm,kept,cap = z.Ints("debt free spare mm kept cap")
    pool,cross,lent = z.Ints("pool cross lent")
    settle = Fragment(lines[1281+delta:1367+delta],{
        88:debt,128:kept,109:mm,154:cross,157:pool,158:lent,
        "free":free,"spare":spare if tag==10 else z.IntVal(0)})
    dom = z.And(words(debt,free,spare,mm,kept,cap,pool,cross,lent),kept<=mm,settle.ok)
    prove("Gains repayment after payment "+key,dom,z.And(
        *settle.flags,settle[175]<=debt,settle[170]+settle[173]==cross+lent,
        funds(settle[172],settle[170],settle[173],cap)>=funds(pool,cross,lent,cap)))

    side,units,idx,unpaid,lock = z.Ints("side units index unpaid locked")
    args = {1:side,2:units,25:idx,159:unpaid,182:lock}
    if tag==10:
        require(lines[1392:1407]==[
            "market.pool = calc172","market.insurance = calc170",
            "market.gains = calc155","market.lent = calc173","if calc189 == 1",
            "for calc190 in 0..12","store64(tail(portfolio), offset + calc190 * 8, 0)",
            "done","else",*[f"store64(tail(portfolio), offset + {a}, calc{n})"
                for a,n in zip(range(56,96,8),(25,159,109,126,182))],"end"],
            "refresh gain destination")
        clear = Fragment(lines[1371:1390],args)
        prove("Gains refresh erase only zero",words(*args.values()),
              z.And(clear.ok,*clear.flags,z.If(clear[189]==1,0,unpaid)==unpaid))
        return

    # A positive unpaid amount implies a positive booked gain and thus
    # zero debt. That excludes both a broke closure and a thin closure.
    missing,threshold,status,mark,now,last,age = z.Ints("missing threshold status mark now last age")
    args.update({7:status,11:last,12:age,18:mark,175:missing,193:threshold,"walk_slot":now})
    trigger = Fragment(lines[1398:1466],args)
    dom = z.And(words(*args.values()),z.Implies(unpaid>0,missing==0))
    prove("Gains 12 no close with unpaid balance",dom,z.And(
        trigger.ok,*trigger.flags,trigger[215]<=1,
        z.Implies(unpaid>0,trigger[215]==1)))
    start,dest = writes(lines)
    extras = {i:z.Int("tail_"+str(i)) for i in (13,28,31,37,39,40,41,109,126,174,215,
                                                   248,"spare")}
    extras.update({23:z.If(status==0,1,0),170:cross,172:pool,173:lent})
    body = Fragment(lines[1466:1609]+lines[1623:start],{**args,**extras})
    legal = z.And(dom,words(*extras.values(),cap),extras[215]<=1,
                  z.Implies(unpaid>0,extras[215]==1))
    prove("Gains closure flags",legal,z.And(*body.flags))
    ok = z.And(legal,body.ok,*body.stale)
    out = lambda name:body[dest[name]]
    erased = out("clear")==1
    prove("Gains liquidation stores",ok,z.And(
        z.If(erased,0,out("unpaid"))==unpaid,
        z.Implies(z.Not(erased),out("index")==idx),
        out("insurance")+out("lent")==cross+lent,
        out("pool")>=pool,out("insurance")>=cross,out("lent")<=lent))
    prove("Gains after liquidation repayments",ok,
          funds(out("pool"),out("insurance"),out("lent"),cap)>=funds(pool,cross,lent,cap))


def walk_group(project,tag,p,bounds,available,remains,total,claim):
    from current_walk_cash import PINS
    key = str(tag)
    row = json.loads((project/"inventory.json").read_bytes())["selectors"][key]
    raw = (project/row["output"]).read_bytes()
    require(row["generated"] and sha256(raw).hexdigest()==PINS[tag]==row["source_sha256"],
            "walk gain binding "+key)
    lines = [""]+[s.strip().replace("look_","") for s in raw.decode("ascii").splitlines()]
    second = 685 if tag==10 else 681
    require(lines[47:627]==lines[second:second+580],"different gain settlement "+key)
    rounded_result(lines,key)
    booking(lines,key)
    walk_stores(lines,tag)

    # The next expression after current_lending's payment block is the
    # residual position gain. Follow this very payment to both stores.
    delta = 4 if tag==10 else 0
    rest = Fragment(lines[1249+delta:1255+delta],{86:claim,150:p[150]})
    prove("Gains "+key+" payment to market and row",bounds,z.And(
        rest.ok,p[156]==p[150],p[155]-rest[159]==total-claim,
        rest[159]+p[150]==claim,z.Implies(rest[159]>0,claim>0)))

    # Gather the proved handoffs. The old market owes at least the
    # distinct members' unpaid sum (Sane). For this one market only the
    # recipient can change. Other members have bookedBy = old posPnl,
    # so each adds zero to both paid and lost.
    prior,owed,rise,fall,entry,index = z.Ints("prior owed rise fall old_entry index")
    removed,member = z.Bools("removed in_subset")
    other = z.Int("other_members")
    dom = z.And(words(prior,owed,rise,fall,entry,index),prior<=owed,
                other>=0,other+prior<=owed,z.Or(rise==0,fall==0),
                z.Implies(entry==index,z.And(rise==0,fall==0)))
    signed = prior+least(rise,MAX-owed)-fall
    # A kept row has entryK = index. A zeroed row no longer contributes
    # a position. In both cases bookedIn agrees with the payment claim.
    booked = sub(z.If(z.And(z.Not(removed),index==entry),prior,signed),0)
    links = z.And(dom,claim==sub(signed,0),total==owed-prior+claim)
    prove("Gains "+key+" bookedBy and distinct others",links,z.And(
        booked==claim,other<=total-claim,claim<=total))
    # Unpaid after clearing is the same residual (clear implies zero).
    # Before/after funds may also include collections and repayments,
    # which were proved monotone. No coverage case is assumed here.
    f,g = z.Ints("initial_funds final_funds")
    actual = z.And(bounds,links,f>=0,f<=available,g>=remains,
                   z.Implies(removed,rest[159]==0))
    unpaid = z.If(removed,0,rest[159])
    paid,lost = sub(booked,unpaid),sub(prior,booked)
    spent = z.If(member,paid+lost,0)
    old = other+z.If(member,prior,0)
    new = other+z.If(member,unpaid,0)
    prove("Gains "+key+" paid and lost from stored residual",actual,z.And(
          paid==p[150],lost==sub(prior,claim),other+unpaid<=p[155],
          old<=new+spent))
    prove("Gains "+key+" subset cover and Tallied step",actual,z.And(
          z.Or(new<=g,g+spent>=f),least(old,f)<=least(new,g)+spent))


def distinct_others():
    # Induction over the distinct remaining portfolios. The upper bound
    # comes from Sane on the list including the recipient, even when the
    # watched group does not contain it.
    a,b,n,unpaid = z.Ints("others_before others_after others_spent unpaid")
    def same(before,after,spent):
        return z.And(before>=0,before==after,spent==0)
    prove("Gains others empty",z.BoolVal(True),same(0,0,0))
    paid,lost = sub(unpaid,unpaid),sub(unpaid,unpaid)
    prove("Gains others unchanged entries",z.And(same(a,b,n),unpaid>=0),
          same(a+unpaid,b+unpaid,n+paid+lost))


def payment(project,tag,p,dom,pool,cross,lent,cap,total,claim):
    # Same checked Fragment as current_lending. Keep the real branch
    # that can pay only a portion of a gain from the realized pool.
    walk = tag in (10,12)
    q,paid,out,left,a,b = ((140,150,155,157,154,158) if walk else (194,198,203,205,202,206))
    available = funds(pool,cross,lent,cap)
    remains = funds(p[left],p[a],p[b],cap)
    bounds = z.And(dom,claim<=total)
    prove("Gains payment and funding "+str(tag),bounds,z.And(
        p[q]==available,p[paid]<=claim,p[out]+p[paid]==total,remains+p[paid]==available,
        z.Implies(p[paid]>0,(total-claim if walk else p[out])<=remains)))
    if walk:
        walk_group(project,tag,p,bounds,available,remains,total,claim)
    else:
        # The joint payment branch can fire only if it leaves all
        # outstanding gains covered. Sane bounds every distinct subset.
        n = z.Int("after_subset")
        prove("Gains joint subset "+str(tag),z.And(bounds,n>=0,n<=p[out]),
              z.Or(n<=remains,remains>=available))
    return observations(project,"gain_funds",2,
        {"balances.key":z.IntVal(0),"paid":p[paid],"claim":claim,"balances.funds":available,
         "balances.outstanding":total},
        {"balances.funds":remains,"balances.outstanding":p[out]},None,bounds,
        "NoRugText.GainsStayBacked payment "+str(tag))


def induction():
    # First induct over ps. bookedIn is arbitrary, even for clipped gains.
    # No assumption that a payment goes to a member of this subset.
    old,new,spent,before,after,book = z.Ints("old new spent before after booked")
    def inv(x,y,g):
        return z.And(x>=0,y>=0,g>=0,x<=y+g)
    prove("Gains empty subset",z.BoolVal(True),inv(0,0,0))
    lost,paid = sub(before,book),sub(book,after)
    prove("Gains paid and lost over ps",z.And(inv(old,new,spent),before>=0,after>=0,book>=0),
          inv(old+before,new+after,spent+lost+paid))
    # Joint payment leaves the remaining total covered. For a partial
    # payment to one portfolio, the other portfolios are covered. A
    # subset containing that portfolio counts the payment in spent.
    f,g,total = z.Ints("funds_in funds_out total_in")
    cover = least(old,f)
    # walk_group derives the first two disjuncts for each of 10/12
    # from the generated residual, payment, book and branch stores.
    preserved = z.Or(g+spent>=f,new<=g,z.And(old<=total,least(total,f)<=g))
    step = z.And(inv(old,new,spent),f>=0,g>=0,preserved)
    prove("Gains arbitrary subset",step,cover<=least(new,g)+spent)
    first,gone = z.Ints("first gone")
    prove("Gains Tallied.done",first>=0,inv(first,first,z.IntVal(0)))
    prove("Gains Tallied.between",inv(first,cover,gone),inv(first,cover,gone+0))
    prove("Gains Tallied.entry",z.And(inv(first,cover,gone),step),
          inv(first,least(new,g),gone+spent))


def verify(project,history):
    cases = history["selectors"]
    writers = sorted(int(k) for k,row in cases.items() if any(
        lo<392 and hi>360 for _,lo,hi in row["market_write_ranges"]))
    require(writers==[2,8,9,10,11,12,15,16,17,23,24],"unclassified gain writer "+str(writers))
    # Creation, resolution and claims are excluded by current_tallied.
    # 8 and 24 cannot reduce cross as checked by current_vault. All
    # other framed tags leave the inputs alone. A bigger pot with
    # the same lent amount can only raise the ceiling at that rate.
    pool,cash,lent,extra,repaid,cap,higher = z.Ints("pool cash lent extra repaid cap higher")
    dom = z.And(words(pool,cash,lent,extra,repaid),cap>=0,higher>=cap,repaid<=lent)
    prove("Gains credit and repayment",dom,z.And(
        funds(pool,cash+extra,lent,higher)>=funds(pool,cash,lent,cap),
        funds(pool+extra,cash+repaid,lent-repaid,cap)>=funds(pool,cash,lent,cap)))
    a,b,r = z.Reals("sum_before sum_after rate")
    prove("Gains nondecreasing cap numerator",z.And(a>=0,a<=b,r>=0),
          a*r<=b*r,"QF_NRA")
    u,v = z.Ints("num_before num_after")
    prove("Gains nondecreasing quotient",z.And(u>=0,v>=u),u/10000<=v/10000)
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["9"]
    raw = (project/row["output"]).read_bytes()
    require(sha256(raw).hexdigest()==cases["9"]["source_sha256"],"Op 9 binding")
    p = Payout(raw.decode("ascii"))
    bounds,allowed,_,_,_ = specification(p,9)
    x,y = (term[0] for term in p.products)
    m = lambda i: p.before["market",i,8]
    prior = funds(m(360),m(368),m(384),x/10000)
    post = funds(m(360),p.after["market",368,8],m(384),y/10000)
    valid = z.And(bounds,p.ok,p.before["market",4,1]!=2)
    prove("Gains live pot withdrawal",valid,z.And(allowed,least(m(376),prior)<=post))
    distinct_others()
    induction()
    return dict(writers=writers,walk_booked_by=[10,12],scope=__doc__,target="NoRugText.GainsStayBacked",
                history_proved=False,formal_equivalence=False)
