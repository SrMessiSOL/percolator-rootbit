"""Keepers.PaidMeansSameResult and Keepers.OrderExample, selector 10.

Replay exactly the two lists from Proofs/KeepersExample with the emitted
body. Compare the final decoded records and the first winner's outstanding
claim. The unsigned calls use one market, slot 100, and the original
PortfolioWorlds defaults. All omitted bytes are unchanged by the write
frame. Arithmetic induction steps for other orders assume Refreshes,
its Sane and stable record semantics, RoomForGains for every distinct
subset, equal participant sets and Paid at both endpoints. They rely on
the ordered walk, scalar products, margin cuts and identity/frame model
used by current_walk_call. They are not a proof of arbitrary chain
histories, the loader, compilation or runtime execution.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_offer_witness import Source, parse, record
import current_walk_call as call
from current_walk_witness import at, post, maximum, DEN
from rootbit_observations import observations
import source_walk as walk
from walk_call_composition import Builder


N = z.IntVal
Z = N(0)
ORDERS = ((12,15,14,12),(15,12,14))
INDEX = 100000000
Q = 1000000


def observe(project,name,count,inputs,before,after,domain,label):
    def fields(values):
        return {"balances."+k:x for k,x in values.items()}
    return observations(project,"keeper_orders_"+name,count,
        {**inputs,**fields(before),"balances.key":Z},fields(after),None,domain,label)


class Refresh(Source):
    # The offer evaluator already implements the common arithmetic,
    # account and tail primitives. Here the side byte is unaligned and
    # the terminal reduction tests three contiguous words for zero.
    def call(self,f,args):
        if f=="load8":
            name,offset = args
            require(type(offset)==int and 136<=offset<904,"position byte")
            return (self.e[name,offset-offset%8] >> (8*(offset%8))) & 255
        if f=="is_zero":
            name,start,width = args
            require(width==24 and start in range(208,904,96),"column span")
            return int(all(self.e[name,i]==0 for i in range(start,start+24,8)))
        return super().call(f,args)


def start():
    # Percolator/Core/Proofs/PortfolioWorlds and Proofs/KeepersExample.
    # Each key n represents the four little-endian words (n,0,0,0).
    state = {}
    record(state,"exchange",key=10,owner=1,lamports=1,size=80,magic=1480934480)
    record(state,"vault",key=13,lamports=1,size=165,tokens=1000)
    record(state,"market",key=101,owner=1,lamports=1,size=472,magic=1347701581,
        mid=1,dex=10,status=0,short_k=INDEX,long_k=INDEX,last=100,age=10,
        wind_down_slot=0,liquidation=0,move_limit=0,mark=Q,mm=0,im=0,minimum=5,
        front=0,short_oi=3*Q,long_oi=3*Q,short_raw=3*Q,long_raw=3*Q,
        pool=0,insurance=0,gains=0,lent=0,buffer=0,legs=3)
    for p in (12,14,15):
        role = "p"+str(p)
        entry,lock = (100140000,20) if p==15 else (99930000,5)
        record(state,role,key=p,owner=1,lamports=1,size=904,magic=1330398800,
               exchange=10,capital=0,locked=lock,mm=0,im=0)
        row = [257,1,101,0,0,0,Q,entry,0,0,0,lock]
        for i in range(96):
            state[role,136+i*8] = row[i] if i<12 else 0
    return state


def example(project,source):
    # parse normally starts at the offer tag test. Give it a temporary
    # start marker before the actual refresh entry guards, then remove
    # only the marker. All original instructions execute in source order.
    i = source.index("require exchange.lamports")
    body = parse(source[:i]+"require tag == 10 else 30\n"+source[i:])[1:]
    require(body[0][0]=="require" and body[-1]==("accept",),"refresh body")
    initial = start()
    totals = sum(max(0,INDEX-initial["p"+str(k),192])*Q//DEN for k in set(ORDERS[0]))
    require(totals==14 and initial["market.gains"]+totals<=MAX and
            ORDERS[0]!=ORDERS[1] and set(ORDERS[0])==set(ORDERS[1]),"RoomForGains and membership")
    finals,logs,contracts = [],[],[]
    for order in ORDERS:
        state = initial.copy()
        trace = []
        for k in order:
            role = "p"+str(k)
            # Exactly one book. Both source loops see the same market
            # record and the second visit commits the stores.
            machine = Refresh(dict(state,tag=10,books=["market"],portfolio=role),
                              {},1,100,None)
            success = machine.run(body)
            require(z.is_true(z.simplify(success)) and not machine.calls,"refresh refused")
            new = {key:machine.e[key] for key in state}
            def values(e,paid):
                return dict(pool=N(e["market.pool"]),owed=N(e["market.gains"]),
                    capital=N(e[role+".capital"]),locked=N(e[role+".locked"]),
                    unpaid=N(e[role,200]),paid=N(paid))
            delta = Q*(INDEX-state[role,192])//DEN
            paid = machine.e["calc156"]
            require(new[role,192]==INDEX and new[role,208]==new[role,216]==new[role,224]==5
                    and new[role+".mm"]==new[role+".im"]==new[role+".locked"]==5
                    and new[role,136]==257 and new[role,184]==Q,"generated row")
            contracts.append(observe(project,"step",4,
                dict(rise=N(max(delta,0)),fall=N(max(-delta,0))),
                values(state,0),values(new,paid),success,"Keepers.OrderExample "+str(order)+" "+str(k)))
            trace.append(dict(portfolio=k,paid=paid,unpaid=new[role,200],
                              pool=new["market.pool"],owed=new["market.gains"]))
            state = new
        require(all(state["p"+str(k),200]==0 for k in set(order)),"Paid endpoint")
        finals.append(state)
        logs.append(trace)
    require(logs[0][0]["unpaid"]==7 and logs[0][0]["paid"]==0 and
            logs[1][1]["paid"]==7 and finals[0]==finals[1],"OrderExample endpoints")
    return logs,contracts


def fill(project,rules):
    # General prefix identity for an arbitrary leg i. D is the combined
    # deficit of older legs, E that of later ones. Credit C is spare after
    # debts have been paid. A revisit has no new price result or debt.
    c,d,e,w,x = z.Ints("first older later gap additional")
    valid = z.And(c>=0,d>=0,e>=0,w>=0,x>=0)
    previous = least(w,walk.excess(c,d))
    residual = walk.excess(c,d+w+e)
    credit = residual+x
    topup = least(w-previous,walk.excess(credit,walk.excess(d,c)))
    prove("Keepers repeat top-up in older-market order",valid,z.And(
        previous+topup==least(w,walk.excess(c+x,d)),
        walk.excess(credit,walk.excess(d+w+e,c))==walk.excess(c+x,d+w+e)))
    held,mm = z.Ints("held mm")
    def step(lock,spare):
        return at(rules,"step",free=Z,due=Z,spare=spare,kept=lock,mm=mm,
                  pool=Z,cross=Z,lent=Z)
    domain = z.And(words(held,mm,c,x),held<=mm,c+x<=MAX)
    a,one = step(held,c)
    b,two = step(one["lock"],one["spare"]+x)
    direct,once = step(held,c+x)
    prove("Keepers paid later or in one visit",domain,z.And(a,b,direct,
        two["lock"]==once["lock"],two["spare"]==once["spare"]))
    return observe(project,"fill",2,dict(margin=mm,additional=x),
        dict(held=held,free=c),dict(held=once["lock"],free=once["spare"]),
        domain,"Keepers.PaidMeansSameResult repeated allocation")


def invariants(rules):
    # On the first visit, RoomForGains bounds every unbooked positive
    # result. The negative move is allowed to be clipped at MAX. Subsequent
    # visits use the stored index and therefore cannot book it twice.
    rise,fall,gain,owed,locked,rest = z.Ints("rise fall gain owed locked rest")
    book = post(rules,"book")
    accepted = z.And(words(rise,fall,gain,owed,locked),gain<=owed,
                     z.Or(rise==0,fall==0),rest>=0,owed+rise+rest<=MAX)
    net = gain+rise-fall
    prove("Keepers first booking and remaining cap",accepted,z.And(
        rules["book"][2],book["gain"]==maximum(net,0),book["owed"]+gain==owed+book["gain"],
        book["owed"]+rest<=MAX,book["used"]+book["due"]==maximum(-net,0),
        book["lock"]+book["used"]==locked))
    repeat,again = at(rules,"book",gain=gain,owed=owed,locked=locked,rise=Z,fall=Z)
    prove("Keepers settled revisit",z.And(words(gain,owed,locked),gain<=owed),
          z.And(repeat,again["gain"]==gain,again["owed"]==owed,
                again["lock"]==locked,again["due"]==0))
    # Source cash identities. The pool and lending cannot both be
    # positive. An advance or a repayment keeps cross + lent fixed.
    pool,cross,lent,used,status = z.Ints("pool cross lent used status")
    lending = z.Or(pool==0,lent==0)
    for name in ("collect","pay","step"):
        _,domain,guard,_,after = rules[name]
        amount = {"collect":used,"pay":-after.get("paid",Z),
                  "step":least(z.Int("free"),z.Int("due"))}[name]
        facts = z.And(domain,guard,lending,gain<=owed) if name=="pay" else z.And(domain,guard,lending)
        prove("Keepers market movement "+name,facts,z.And(
            after["pool"]-after["lent"]==pool-lent+amount,
            after["cross"]+after["lent"]==cross+lent,
            z.Or(after["pool"]==0,after["lent"]==0)))
    p = post(rules,"pay")
    prove("Keepers payment removes precisely the stored claim",z.And(
        rules["pay"][1],rules["pay"][2],gain<=owed),z.And(
        p["gain"]+p["paid"]==gain,p["owed"]+p["paid"]==owed,
        z.Implies(status!=0,p["paid"]==0)))
    # Every successful refresh can cover every debt. The header starts
    # its ordered fill with the exact surplus.
    cash,debt = z.Ints("free total")
    prove("Keepers all losses collected",z.And(rules["gate"][1],rules["gate"][2]),
          z.And(debt<=cash,post(rules,"gate")["spare"]==cash-debt))
    # Free plus the lock excess plus payment is the actual first
    # carry. On a repeat, the previously filled lock is clipped already.
    left,mm,paid,prior,charge = z.Ints("left mm paid debt due")
    look = post(rules,"look")
    prove("Keepers source credit and release",z.And(rules["look"][1],rules["look"][2]),
          z.And(look["kept"]==least(left,mm),
                look["free"]==cash+left-least(left,mm)+paid,
                look["debt"]==least(prior+charge,MAX)))
    spare,kept = z.Ints("spare kept")
    step = post(rules,"step")
    fill = least(spare,mm-kept)
    prove("Keepers ordered debit and fill",z.And(
        rules["step"][1],rules["step"][2],charge<=cash),z.And(
        step["missing"]==0,step["free"]==cash-charge,
        step["spare"]==spare-fill,step["lock"]==kept+fill,step["lock"]<=mm))
    # The current payment and residual partition the claim remaining
    # after earlier payments, even for a repeated visit.
    stream,old_paid,outstanding = z.Ints("stream old_paid outstanding")
    prove("Keepers cumulative payment prefix",z.And(
        stream>=0,old_paid>=0,stream==old_paid+gain,
        rules["pay"][1],rules["pay"][2],gain<=owed,
        outstanding==p["gain"]),stream==old_paid+p["paid"]+outstanding)
    # Cleared slots cannot hide unpaid claims. Otherwise the same market,
    # side and units survive and the index and margins are the fixed ones.
    row = post(rules,"row")
    side,units,unpaid,lock,mm,im,index = z.Ints("side units unpaid lock mm im index")
    flat = side==0
    facts = z.And(rules["row"][1],rules["row"][2],z.Implies(flat,z.And(units==0,lock==0)))
    prove("Keepers endpoint slot",facts,z.And(
        (row["cleared"]==1)==z.And(flat,unpaid==0),row["unpaid"]==unpaid,
        z.Implies(row["cleared"]==0,z.And(row["entry"]==index,row["mm"]==mm,
                                         row["im"]==im,row["lock"]==lock))))


def uniqueness():
    # Sum over the common distinct participant set. Each initial position
    # contributes one booked gain and one loss. Repeats merely pay down
    # the residual, and inactive markets never make a payment.
    full,initial,loss,paid1,paid2,left1,left2 = z.Ints(
        "full initial loss paid1 paid2 left1 left2")
    active = z.Int("status")==0
    common = z.And(full>=0,initial>=0,loss>=0,paid1>=0,paid2>=0,
        paid1+left1==full,paid2+left2==full,
        z.If(active,z.And(left1==0,left2==0),z.And(paid1==0,paid2==0)))
    prove("Keepers Paid fixes payment per position",common,z.And(paid1==paid2,left1==left2))
    pool,cross,lent,owed = z.Ints("pool cross lent owed")
    a,b,c,d,e,f,g,h = z.Ints("pool1 cross1 lent1 owed1 pool2 cross2 lent2 owed2")
    def market(p,x,l,o,paid,waiting):
        return z.And(words(p,x,l,o),z.Or(p==0,l==0),p-l==pool-lent+loss-paid,
                     x+l==cross+lent,o+initial==owed+waiting)
    results = z.And(common,words(pool,cross,lent,owed),
                    market(a,b,c,d,paid1,left1),market(e,f,g,h,paid2,left2))
    prove("Keepers unique market words",results,z.And(a==e,b==f,c==g,d==h))
    # Apply the per-position equality under the common finite sum over
    # this portfolio. Released and due are first-visit totals, determined
    # solely by the initial locks and booked results. The lock recurrence
    # applies with this cumulative surplus, regardless of revisit count.
    cap,released,due,previous,gap,later,base = z.Ints(
        "cap released total_debt prior_deficits deficit later_deficits base")
    summary = z.And(words(cap,base),released>=0,due>=0,previous>=0,gap>=0,later>=0,
                    paid1==paid2,paid1>=0,due<=cap+released+paid1)
    def endpoint(paid):
        available = cap+released+paid-due
        increase = least(gap,walk.excess(available,previous))
        return base+increase,walk.excess(available,previous+gap+later)
    lock1,cap1 = endpoint(paid1)
    lock2,cap2 = endpoint(paid2)
    prove("Keepers same final lock and capital",summary,z.And(lock1==lock2,cap1==cap2))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    verify_image(build,(project/"program.elf").read_bytes())
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["10"]
    name,pin = call.PINS[10]
    data = (project/name).read_bytes()
    digest = sha256(data).hexdigest()
    frame = history["selectors"]["10"]
    require(build["compiler"]==CURRENT_COMPILER and build["reference"]==UPSTREAM and
            10 in build["generated"] and row["generated"] and row["output"]==name and
            digest==pin==row["source_sha256"]==build["bindings"]["10"]["source"]==
            frame["source_sha256"] and not frame["external_calls"] and not frame["closed"],
            "Keepers refresh binding")
    source = data.decode("ascii")
    guards,tail = walk.parse(source,10)
    lines = [""]+[s.strip().replace("look_","") for s in source.splitlines()]
    require(lines[47:627]==lines[685:1265],"different refresh replay")
    chain = Builder(project)
    call.booking(chain,lines)
    call.first_visit(chain,lines)
    call.gate(chain,10,guards)
    call.second_visit(chain,10,lines)
    call.row_effect(chain,10,lines)
    call.reduction(chain,10,tail)
    invariants(chain.rules)
    uniqueness()
    logs,contracts = example(project,source)
    contracts.append(fill(project,chain.rules))
    return dict(targets=["Keepers.PaidMeansSameResult","Keepers.OrderExample"],
                scope=__doc__,source_sha256={"10":digest},selectors=[10],orders=logs,
                contracts=contracts,history_proved=False,formal_equivalence=False)
