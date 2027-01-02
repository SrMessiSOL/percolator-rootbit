"""Headline 4b, the active-market arithmetic of Lent.Balanced.

Use the two index and residue stores on 4, settlement and debt collection
on 10/12, the two collections on 11/15/23 and their actual payout blocks.
Show that the signed sum of open dues stays below the room of the market
under the transition premises. When every position is settled, derive
Balanced.covers and combine it with Positions.Lending. The induction
cases assume the stated portfolio support and frame hypotheses. This is
not a Reached, EntryStep or compiled execution proof.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, TAGS, verify_image
from current_funding import move
from current_lending import section
from current_price_call import Invocation
from current_trading import observe
from current_walk import writes
from source_walk_close import Fragment


S = 10**10
RAW = 10**16


def room(pool,lent,owed,left,right):
    return S*(pool-lent-owed)-left-right


def price(project,p,name,offset):
    m,r,w = p.before_word,p.reg,p.after_word
    k,oi,raw,rem = (m(i+offset) for i in (304,320,336,424))
    index,res = w(304+offset),w(424+offset)
    u = z.If(raw==0,1,raw)
    win = r(127)==int(name=="long")
    num,q,whole = (p.values[name+"_"+key] for key in ("num","q","whole"))
    f = num-whole
    base = z.And(*p.domain,oi<=raw,raw<=RAW,words(r(127),r(132)),r(127)<=1,
                 r(132)<=RAW,0<=num,num<=MAX**2,0<=whole,whole<=MAX**2,
                 words(q,f),f<u,q<=r(132))
    idx,credit = move(k,rem,u,q,f,win)
    # Separate the low-word remainder identity from the two index
    # directions. Both directions use the same verified operands.
    accepted = z.And(base,p.links[name],p.gates[name])
    args = z.And(
          p.operands[name+"_num"][0]==z.If(raw==0,1,oi),
          p.operands[name+"_num"][1]==r(132),p.operands[name+"_q"][1]==u,
          p.operands[name+"_whole"][0]==q,p.operands[name+"_whole"][1]==u,
          r(146 if name=="long" else 183)==q,r(149 if name=="long" else 186)==f)
    prove("Lent.price_owes operands "+name,accepted,args)
    for direction in (True,False):
        prove("Lent.price_owes stores "+name+" "+str(direction),
              z.And(accepted,args,win==direction),
              z.And(index==idx,res==credit,words(index,res)))
    carry = z.If(win,index-k,k-index)-q
    domain = z.And(base,index==idx,res==credit,words(index,res))
    # Remove the q whole units, so the remaining change is only a
    # possible carry. For an empty side the prior remainder is discarded.
    span = z.If(carry==1,u,0)
    prove("Lent.side_money residue "+name,domain,z.And(
          z.Or(carry==0,carry==1),
          z.If(raw==0,z.And(res==0,oi==0),
               z.If(win,res+span<=rem+f,res+f<=rem+span))))
    return observe(project,"lent_return_side",2,
          dict(units=u,fraction=f,wins=z.If(win,1,0)),
          dict(residue=rem),dict(residue=res,carry=carry),domain,
          "Lent.price_owes "+name)


def price_balance():
    raw,oi,step,q,f,c,change,rem,after = z.Reals(
        "raw oi step quotient fraction carry change rem after")
    for sign in (1,-1):
        # Instantiate with a positive raw count and the actual Euclidean
        # division, or use the empty-side case of the residue proof.
        live = z.And(raw>0,oi*step==q*raw+f,change==sign*(q+c),
                     after-rem+sign*c*raw<=sign*f)
        prove("Lent side signed change "+str(sign),z.Or(
              live,z.And(raw==0,oi==0,after==0,rem>=0)),
              raw*change+after-rem<=sign*oi*step,"QF_NRA")
    # Induction over the exact list of sided positions. Accumulate the
    # two counts independently. The two sides need not have equal raw.
    d,d2,l,r,a,b,x,k = z.Reals("dues dues_after long_raw short_raw delta_l delta_s units gap")
    prove("Lent dues_shift empty",x>=0,0==x*0,"QF_NRA")
    for long in (True,False):
        shift = a if long else b
        prove("Lent dues_shift append "+str(long),d2==d+l*a+r*b,
              d2+x*(k+shift)==d+x*k+(l+x if long else l)*a+(r if long else r+x)*b,"QF_NRA")
    # Equal OI and opposite signs give a common amount with opposite
    # contributions even after funding. Other words of room are framed.
    old,new,long,short,dl,ds,bill = z.Ints("before after long short dl ds bill")
    due = z.Int("prior_dues")
    prove("Lent Balanced price",z.And(due<=old,
          long+dl<=bill,short+ds<= -bill,new==old-dl-ds),
          due+long+short<=new)


def payment(project,tag,lines):
    walk = tag in (10,12)
    pool,lent,owed,claim,cash,cap,live = z.Ints("pool lent owed claim cash cap live")
    if walk:
        block = section(lines,129,159)
        env = {81:cash,84:lent,83:pool,78:owed,86:claim,23:live}
        base,rate,paid,left,debt,total = 132,22,150,157,158,155
    else:
        block = section(lines,183,207)
        env = {178:cash,181:lent,180:pool,166:owed,182:claim,4:live}
        base,rate,paid,left,debt,total = 186,1,198,205,206,203
    # A stronger claim than a particular lending ceiling: every
    # representable quotient is permitted in this balance equation.
    expr = f"let calc{base+1}:u128 = u128(calc{base}) * u128(calc{rate}) / u128(10000)"
    block[block.index(expr)] = f"let calc{base+1}:u128 = u128(quotient)"
    p = Fragment(block,{**env,"quotient":cap})
    dom = z.And(words(*env.values(),cap),claim<=owed,live<=1,p.ok)
    prove("Lent payout preserves room "+str(tag),dom,z.And(
          p[left]-p[debt]-p[total]==pool-lent-owed,p[paid]+p[total]==owed))
    name = "gains" if walk else "totalPosPnl"
    require([s for s in lines if s.startswith("market."+name+" = ")]==
            [f"market.{name} = calc{total}"],"Lent gain store")
    return observe(project,"lent_return_payment",2,dict(paid=p[paid]),
          dict(pool=pool,lent=lent,owed=owed),dict(pool=p[left],lent=p[debt],owed=p[total]),
          dom,"Lent payout "+str(tag))


def walk_book(tag,lines):
    # First collect from the lock. The signed booked amount is the
    # credited gain minus the rounded fall before applying old gains.
    pool,lent,cash,owed,prior,lock,up,down = z.Ints(
        "pool lent cash owed prior lock rise fall")
    env = {32:pool,33:cash,34:owed,35:lent,4:prior,5:lock,49:up,65:down}
    book = Fragment(lines[216:332],env)
    valid = z.And(words(*env.values()),prior<=owed,z.Or(up==0,down==0),book.ok)
    result = least(up,MAX-owed)-down
    prove("Lent walk booking and locked collection "+str(tag),valid,z.And(
          book[83]-book[84]-book[78]+book[88]==pool-lent-owed-result,
          book[86]<=book[78]))
    free,debt = z.Ints("free debt")
    pay = Fragment(section(lines[1000:],166,176),
                   {88:debt,154:cash,157:pool,158:lent,"free":free})
    prove("Lent walk capital collection "+str(tag),z.And(
          words(pool,lent,cash,debt,free),pay.ok),
          z.And(pay[172]-pay[173]+pay[175]==pool-lent+debt,
                pay[175]==debt-least(free,debt)))
    # Refresh has enough free capital for all debts. In liquidation
    # check that an active result recovers the missing balance in full.
    if tag==10:
        prove("Lent refresh all debts",z.And(words(debt,free),debt<=free),
              debt-least(free,debt)==0)
        return
    start,dest = writes(lines)
    args = {n:z.Int("arg_"+str(n)) for n in
            (1,2,7,11,12,13,18,25,28,31,37,39,40,41,109,126,159,170,172,173,
             174,175,182,215,248,"spare","walk_slot")}
    args[23] = z.If(args[7]==0,1,0)
    missing = args[175]
    threshold = z.Int("threshold")
    trigger = Fragment(lines[1398:1466],{**{k:v for k,v in args.items() if k!=215},193:threshold})
    prove("Lent missing debt triggers closure",z.And(words(*args.values(),threshold)),
          z.And(*trigger.flags,trigger.ok,trigger[215]<=1,
                z.Implies(missing>0,trigger[215]==0)))
    p = Fragment(lines[1466:1609]+lines[1623:start],args)
    base = z.And(words(*args.values()),args[215]<=1,
                 z.Implies(missing>0,args[215]==0))
    prove("Lent liquidation flags",base,z.And(*p.flags))
    prove("Lent active close recovers the missing amount",z.And(
          base,p.ok,*p.stale,p[dest["status"]]==0),
          p[dest["pool"]]-p[dest["lent"]]==args[172]-args[173]+missing)


def trade_collections(tag,lines):
    # The first collection takes the locked amount. The second takes
    # all remaining debt. The second trader starts at the first output.
    pool,cash,lent,used,debt,a,b = z.Ints("pool cash lent used debt left right")
    for block,env,left,front,amount in (
        ((116,121),{"r6":pool,"r7":cash,"r9":lent,112:used},119,120,used),
        ((125,132),{119:pool,117:cash,120:lent,123:debt},128,129,debt),
        ((168,173),{128:pool,126:cash,129:lent,164:used},171,172,used),
        ((177,183),{171:pool,169:cash,172:lent,175:debt,122:a,174:b},180,181,debt)):
        p = Fragment(section(lines,*block),env)
        prove("Lent fill collection "+str((tag,left)),z.And(words(*env.values()),p.ok),
              p[left]-p[front]==pool-lent+amount)
    # Change in owed for a positive credit or a cancellation of prior
    # gain. Keep each input independent of the corresponding other fill.
    total,credit,cancel,loss = z.Ints("owed credit cancel loss")
    for d,prior in ((0,"r8"),(52,114)):
        # The role permutation precedes the shared section. Its SSA
        # numbers retain their original numbering under rename().
        key = {11:("r28","r35"),15:("prior190","prior197"),
               23:("prior52","prior59")}[tag][int(d!=0)]
        rise,fall,old = z.Ints("rise fall old")
        b = Fragment(section(lines,103+d,112+d),{prior:total,key:old,85+d:rise,101+d:fall})
        domain = z.And(words(total,old,rise,fall),old<=total,z.Or(rise==0,fall==0))
        prove("Lent fill net result "+str((tag,d)),domain,z.And(
              b.ok,b[106+d]==least(rise,MAX-total),b[109+d]+b[110+d]==fall))
        env = {prior:total,106+d:credit,109+d:cancel,110+d:loss,112+d:used}
        p = Fragment(section(lines,113+d,116+d)+section(lines,123+d,125+d),env)
        proof = z.And(words(*env.values()),used<=loss,credit<=MAX-total,p.ok)
        prove("Lent fill books "+str((tag,d)),proof,z.And(
              p[114+d]==total+credit-cancel,p[123+d]+used==loss,
              pool-lent+used+p[123+d]-p[114+d]==pool-lent-total-(credit-cancel-loss)))


def induction():
    # Exact negative loss ceiling is valid under LossesFit. Clipping
    # gains against available totalPosPnl headroom only helps the bound.
    up,down,owed = z.Ints("up_product down_product owed")
    due = up-down
    result = least(least(up/S,MAX),MAX-owed)-least((down+S-1)/S,MAX)
    prove("Lent booking_rounds",z.And(words(owed),up>=0,down>=0,z.Or(up==0,down==0),
          due/S>= -MAX),S*result<=due)

    # Write net for realizedPool - crossMarginLent - totalPosPnl.
    # A walk collects its remaining debt after paying gains. A trade
    # collects before payment. Payment itself preserves net.
    net,book,paid,after,loss,debt,missing = z.Ints(
        "net booked_net paid_net final_net result debt missing")
    collected = z.Int("net_after_capital")
    prove("Lent portfolio room",z.And(debt>=0,missing>=0,missing<=debt,
          book+debt==net-loss,paid==book,collected+missing==paid+debt,after==collected+missing),
          after==net-loss)
    a,b = z.Ints("first_result second_result")
    prove("Lent fill_room",z.And(book==net-a,paid==book-b,after==paid),after==net-a-b)
    # A credit is rounded down and a loss up. Other positions have
    # unchanged dues. Newly settled, erased and flat legs contribute 0.
    before,new,other,old,rounded,rest = z.Ints("dues new_dues others old booked rest")
    prove("Lent Balanced.booked empty",old==0,z.IntVal(0)<=old)
    prove("Lent Balanced.booked append",z.And(rounded*S<=old,loss*S<=rest),
          (rounded+loss)*S<=old+rest)
    rem = z.Int("sum_rem")
    prove("Lent Balanced.booked",z.And(before==other+old,new==other,
          before<=S*net-rem,rounded*S<=old,after==net-rounded),new<=S*after-rem)
    prove("Lent Balanced.frame",z.And(before<=S*net-rem,new==before,after==net),
          new<=S*after-rem)
    require(room(0,0,0,0,0)==0,"Balanced.fresh")
    units,index,entry = z.Reals("units k entry")
    prove("Lent due_settled",index==entry,units*(index-entry)==0,"QF_NRA")
    prove("Lent sum_zero",z.And(before==0,old==0),before+old==0)
    pool,lent,gains,l,r = z.Ints("pool lent gains left right")
    settled = z.And(words(pool,lent,gains,l,r),0<=room(pool,lent,gains,l,r))
    prove("Lent Balanced.covers",settled,lent+gains<=pool)
    prove("LentCrossMarginBufferComesBack",
          z.And(settled,z.Or(pool==0,lent==0)),lent==0)


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    rows = history["selectors"]
    require(build["compiler"]==history["compiler"]==CURRENT_COMPILER and
            build["reference"]==history["reference"]==UPSTREAM and sorted(map(int,rows))==TAGS,
            "Lent history binding")
    sources,hashes = {},{}
    for tag in (2,4,10,11,12,15,23):
        key = str(tag)
        row = inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and not row["linked_only"] and
                row["source_sha256"]==build["bindings"][key]["source"]==
                rows[key]["source_sha256"]==digest,"Lent source "+key)
        sources[tag],hashes[key] = raw.decode("ascii"),digest
    require("for word in 0..16" in sources[2] and "store64(market.empty, word * 8, 0)" in sources[2],
            "Lent empty room")
    require(not rows["4"]["portfolio_write_ranges"] and all(
            hi<=360 or lo>=392 for _,lo,hi in rows["4"]["market_write_ranges"]),
            "price changes the pool or portfolios")
    p = Invocation(sources[4])
    contracts = [price(project,p,"long",0),price(project,p,"short",8)]
    price_balance()
    for tag in (10,11,12,15,23):
        delta = {15:159,23:29}.get(tag,0)
        def rename(m):
            n = int(m[1])
            if 5<=n<delta+85:
                return "prior"+str(n)
            return "calc"+str(n-delta if n>=delta+85 else n)
        lines = [""]+[re.sub(r"\bstep_fn2_calc(\d+)\b",rename,s.strip()).replace("step_read_","r")
                        for s in sources[tag].splitlines()]
        require(all(hi<=424 or lo>=440 for _,lo,hi in rows[str(tag)]["market_write_ranges"]),
                "Lent residue frame "+str(tag))
        if tag in (10,12):
            lines = [s.replace("look_","") for s in lines]
            walk_book(tag,lines)
        else:
            trade_collections(tag,lines)
        contracts.append(payment(project,tag,lines))
    induction()
    return dict(target="Headline.LentCrossMarginBufferComesBack",scope=__doc__,contracts=contracts,
                source_sha256=hashes,history_proved=False,formal_equivalence=False,
                assumptions=[
                    "Active continuing market, Sane including Lending, ExactCounts, LossesFit and exact arithmetic cuts",
                    "Complete distinct support for dues, ordinary list induction and stable portfolio lookups",
                    "Prices preserve positions. Other non-booking steps frame room and dues on active markets",
                    "Rounded products at fill inputs. On 15 the cut is after netting credit, cancellation and loss",
                    "Current_lending store joins, current_backed walk rounding and full refresh debt coverage",
                    "Booked rows settled or removed, other dues unchanged, no aliasing, matcher preserves Core records",
                    "These are cases of Balanced preservation, not a global proof of ReachedWithLossesInFull"])
