"""TakeoverText pieces on consecutive generated Op 15 executions.

One uncut long, one cut long, one cut short. All start with one position
on the losing portfolio and none on the taker. Run a partial takeover,
then a maximum request on exactly the resulting accounts and market.
Check the specialized arithmetic of Hit, both fee limits, the remaining
lock, counts and complete market frame. Also vary the units of an
uninvolved holder symbolically over the entire available amount on
each side. Include rejected too-small requests. The algebra for composing
fee bounds is separate from the three concrete source traces.

Assume the loaded ABI, distinct authorized roles, sane global state,
vault coverage, stable clock, no intervening operation and the Op 15
word semantics of current_offer_witness. Quantities and rates below
are examples, not extra protocol limits. No universal takeover theorem,
transaction setup proof or runtime equivalence is claimed.
"""
from hashlib import sha256
import json

import z3 as z
from backing_invariants import MAX, prove, require
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_offer_witness import (
    MARK, MM_RATE, IM_RATE, Q, OLD_SLOT, Source, initial, native, parse, portfolio, up,
)
from source_offer import PINS


TARGETS = ["TakeoverText."+name for name in (
    "EveryPieceHelps","PiecesCostNoMore","MarketStays","OthersKeepTheirs",
    "TheFee","TakesWhatIsNeeded","NoTinyPieces")]
BOOK = "book1."
SIDES = {1:"Long",2:"Short"}
LIQ_RATE = 100
TRUE = z.BoolVal(True)


def fee_algebra():
    # Price bound. Use the floor inequality once on the two gross
    # notionals and once on their two fees. All factors are nonnegative.
    a,b,c = z.Ints("piece_a piece_b piece_c")
    for divisor in (1_000_000,10_000):
        prove("PiecesCostNoMore floor "+str(divisor),z.And(a>=0,b>=0,c>=a+b),
              a/divisor+b/divisor<=c/divisor)

    # Lock bound. D * combined_slack has an exact decomposition into
    # nonnegative terms. The middle lock cannot exceed the first lock
    # less its fee when a second successful call still finds it short.
    h,l,m,x,y,f,g = z.Ints("basis first_lock middle_lock removed_1 removed_2 paid_1 paid_2")
    d = h-x
    combined = l*(x+y)-(f+g)*h
    first,second = l*x-f*h,m*y-g*d
    weighted = (d-y)*first+h*second+h*y*(l-f-m)
    prove("PiecesCostNoMore lock identity",TRUE,z.simplify(d*combined-weighted,som=True)==0)
    p,r,s,t,w = z.Reals("positive_weight remainder first_part second_part third_part")
    prove("PiecesCostNoMore positive weighting",z.And(p>0,s>=0,t>=0,w>=0,p*r==s+t+w),
          r>=0,"QF_NRA")


def base(role):
    return 136+(OLD_SLOT if role=="loser" else 0)*96


def leg(state,role,offset):
    return state[role,base(role)+offset]


def cash(state,role):
    return state[role+".cash"]+state[role+".locked"]


def total_units(state,side):
    return state[BOOK+"rawBasis"+SIDES[side]]


def counts(state,side):
    def on(role):
        return leg(state,role,48) if leg(state,role,0)//256%256==side else 0
    return total_units(state,side),on("loser"),on("taker")


def size(raw,total):
    return raw*Q//total


def margin(raw,total,rate):
    if not raw:
        return 0
    contracts = up(raw*Q,total)
    extra = up(contracts,2_000_000) if total>Q else 0
    return max(1,up(up(contracts*MARK,1_000_000)*rate,10_000)+extra)


def start(market_fields,side,total,raw,lock):
    e = initial(15,1)
    # Supply all fields in the pinned market layout, including those
    # the generated body never reads. No anonymous extension fields.
    for field in market_fields:
        e.setdefault(BOOK+field,0)
    e[BOOK+"rawBasis"+SIDES[side]] = total
    e[BOOK+"activeLegs"] = 2+int(total>raw)
    portfolio(e,"taker",43,2_000)
    portfolio(e,"loser",44,0,side,lock)
    e["loser",base("loser")+48] = raw
    e["loser.mm"] = e["loser",base("loser")+72] = margin(raw,total,MM_RATE)
    e["loser.im"] = e["loser",base("loser")+80] = margin(raw,total,IM_RATE)
    return e


def execute(body,state,asked):
    machine = Source(state,{(1,8):asked},9,100,None)
    ok = machine.run(body)
    # Carry all account and table locations, no temporaries or indices.
    return ok,{k:machine.e[k] for k in state}


def hit(state,side,asked):
    # TakeoverWords.Hit, using the old market and cached position only.
    total,raw,_ = counts(state,side)
    mm,lock = leg(state,"loser",72),leg(state,"loser",88)
    held = size(raw,total)
    require(mm>lock and held>0 and state["loser.cash"]==0,"short position")
    rounding = 6 if total<=Q else 6+2*(MARK//1_000_000)
    def enough(short):
        value = up((short+rounding)*10_000,MM_RATE-LIQ_RATE)
        return up(value*1_000_000,MARK)
    priced = up(up(10_000,MM_RATE)*1_000_000,MARK)
    smallest = max(1,priced,enough(0))
    target = max(smallest,enough(mm-lock))
    needed = held if max(0,held-target)<=smallest else target
    q = min(asked,needed)
    removed = raw if q==held else up(q*total,Q)
    added = q*total//Q
    return dict(held=held,minimum=smallest,enough=enough(mm-lock),needed=needed,
                requested=asked,quantity=q,rounding=rounding,maintenance=mm,lock=lock,
                removed=removed,added=added,value_fee=(q*MARK//1_000_000)*LIQ_RATE//10_000,
                lock_share=lock*removed//raw)


def observe_amount(project,body,old,h,success,label):
    # The first inadmissible quantity immediately below smallest keeps
    # every other account, role and wire field fixed.
    bad = h["minimum"]-1
    small,_ = execute(body,old,bad)
    prove(label+" rejects a tiny piece",TRUE,z.Not(small))
    request = z.Int("piece_request")
    domain = z.Or(request==h["requested"],request==bad)
    admitted = z.If(request==bad,small,success)
    args = {k:h[k] for k in ("held","minimum","enough","rounding","maintenance","lock")}
    return native(project,"pieces_amount",3,dict(requested=request,**args),
                  dict(needed=0,quantity=0),dict(needed=h["needed"],quantity=h["quantity"]),
                  domain,admitted,label+" minimum and target")


def observed(state,side):
    total,x,y = counts(state,side)
    lock = leg(state,"loser",88)
    return dict(raw=total,origin=x,recipient=y,legs=state[BOOK+"activeLegs"],
                locked=lock,capital=state["loser.cash"],taker_cash=cash(state,"taker"),
                missing=leg(state,"loser",72)-lock)


def other(project,before,after,side,label,success):
    # Per Sane, an uninvolved position uses at most the remaining units.
    # It is not among the writable roles in this execution.
    old,x,y = counts(before,side)
    new,u,v = counts(after,side)
    require(old-x-y==new-u-v>=0 and Q<=new<=old,"outside units")
    amount = z.Int("other_units")
    domain = z.And(0<=amount,amount<=old-x-y)
    prior,later = (amount*Q/den for den in (old,new))
    prove(label+" outside contracts",domain,z.And(prior<=later,later<=prior+2,later<=amount))
    if old==15001:
        prove(label+" actual rounding gain",z.And(domain,amount==old-x-y),later==prior+1)
    return native(project,"pieces_other",3,
                  dict(amount=amount,units_before=old,units_after=new,prior=prior,later=later),
                  dict(former=0,current=0),dict(former=prior,current=later),
                  domain,success,label+" outside "+SIDES[side])


def check_frame(fields,old,new,side):
    # MarketStays includes the full record, beyond the fields touched
    # by the monetary computation. CountsFollow compares BOTH directions.
    for key in fields-{"rawBasisLong","rawBasisShort","activeLegs"}:
        require(old[BOOK+key]==new[BOOK+key],"changed market field "+key)
    for action in SIDES:
        total,x,y = counts(old,action)
        changed,u,v = counts(new,action)
        require(changed<=total and changed+x+y==total+u+v,"raw counts")
        require(action==side or total==changed,"opposite units")
    def active(state):
        return sum(int(leg(state,role,48)!=0) for role in ("loser","taker"))
    require(new[BOOK+"activeLegs"]+active(old)==old[BOOK+"activeLegs"]+active(new),
            "active leg count")
    for role in ("loser","taker"):
        # A full transfer clears the entire losing row. Neither side
        # may silently create another position in a different place.
        raw = leg(new,role,48)
        total = total_units(new,side)
        mm,im = margin(raw,total,MM_RATE),margin(raw,total,IM_RATE)
        lock = min(mm,cash(new,role))
        require(new[role+".locked"]==lock and new[role+".mm"]==mm and new[role+".im"]==im,
                "portfolio sums")
        expected = [1+256*side,1,101,201,301,401,raw,0,0,mm,im,lock] if raw else [0]*12
        for row in range(8):
            location = 136+96*row
            actual = [new[role,location+8*j] for j in range(12)]
            require(actual==(expected if location==base(role) else [0]*12),
                    ("unexpected position",role,row,actual,expected))


def step(project,body,fields,old,side,asked,label,reports):
    h = hit(old,side,asked)
    ok,new = execute(body,old,asked)
    prove(label+" actual successful source call",TRUE,ok)
    reports.append(observe_amount(project,body,old,h,ok,label))
    check_frame(fields,old,new,side)
    before,after = observed(old,side),observed(new,side)
    q = h["quantity"]
    gone = before["origin"]-after["origin"]
    require(gone==h["removed"] and after["recipient"]-before["recipient"]==h["added"],
            "rounded handover")
    remains = size(after["origin"],after["raw"])
    require(q<=h["held"] and abs(h["held"]-remains-q)<=1 and
            ((after["origin"]==0)==(h["held"]==q)),"TakesWhatIsNeeded")
    if after["origin"]:
        require(h["minimum"]<=min(q,remains),"NoTinyPieces")
        require(0<=after["missing"]<before["missing"] and
                (asked<h["needed"] or after["missing"]==0),"EveryPieceHelps")
    fee = min(h["value_fee"],h["lock_share"])
    require(fee>0 and cash(old,"loser")-cash(new,"loser")==fee==
            cash(new,"taker")-cash(old,"taker"),"TheFee")
    args = {k:h[k] for k in ("removed","added","value_fee","lock_share")}
    args["next_margin"] = margin(before["origin"]-h["removed"],
                                 before["raw"]-h["removed"]+h["added"],MM_RATE)
    reports.append(native(project,"pieces_transfer",5,args,before,after,TRUE,ok,label+" transfer"))
    for action in SIDES:
        reports.append(other(project,old,new,action,label,ok))
    return new,ok,dict(quantity=q,needed=h["needed"],gone=gone,fee=fee,
                    remaining=after["origin"],missing=after["missing"])


def pair(project,body,fields,side,total,raw,lock,label,reports):
    old = start(fields,side,total,raw,lock)
    middle,ok_a,a = step(project,body,fields,old,side,1003,label+" first",reports)
    end,ok_b,b = step(project,body,fields,middle,side,MAX,label+" next",reports)
    require(a["quantity"]<a["needed"] and a["missing"]>0 and
            b["quantity"]==b["needed"] and b["missing"]==0,"partial then enough")
    # The initial loser has no free cash. Measure the debit from both
    # final fields, including any released collateral after the second hit.
    spent = cash(old,"loser")-cash(end,"loser")
    fee1,fee2 = a["fee"],b["fee"]
    x,y = a["gone"],b["gone"]
    combined = a["quantity"]+b["quantity"]
    first_lock = leg(old,"loser",88)
    second_lock = leg(middle,"loser",88)
    remains = raw-x
    require(raw==leg(old,"loser",48) and remains==leg(middle,"loser",48) and
            0<y<=remains and spent==fee1+fee2 and first_lock==lock,
            "consecutive takeover chain")
    # Instantiate all three sign obligations of the weighted identity.
    first_gap = lock*x-fee1*raw
    next_gap = second_lock*y-fee2*remains
    freed = lock-fee1-second_lock
    require(min(first_gap,next_gap,freed)>=0,"component fee bounds")
    paid_scale = spent*raw
    lock_scale = lock*(x+y)
    require((lock_scale-paid_scale)*remains==
            (remains-y)*first_gap+raw*next_gap+raw*y*freed,"weighted fee identity")
    require(spent<=((combined*MARK)//1_000_000)*LIQ_RATE//10_000 and paid_scale<=lock_scale,
            "PiecesCostNoMore")
    args = dict(first=a["quantity"],second=b["quantity"],paid_first=fee1,paid_second=fee2,
                lost_first=x,lost_second=y,final_lock=end["loser.locked"],final_free=end["loser.cash"])
    before = dict(basis=raw,initial_lock=lock,spent=0,cost_scaled=0,quantity=0,
                  weighted_fee=0,weighted_lock=0)
    after = dict(before,spent=spent,cost_scaled=spent*100,quantity=combined,
                 weighted_fee=paid_scale,weighted_lock=lock_scale)
    reports.append(native(project,"pieces_pair",4,args,before,after,TRUE,
                          z.And(ok_a,ok_b),label+" both fees"))
    return dict(side=SIDES[side],side_units=total,original_units=raw,initial_lock=lock,
                first=a,second=b,fees=spent,fee_cap=combined//100,
                share_cap=lock_scale//raw,final_side_units=total_units(end,side))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["15"]
    verify_image(build,(project/"program.elf").read_bytes())
    raw = (project/row["output"]).read_bytes()
    digest = sha256(raw).hexdigest()
    frame = history["selectors"]["15"]
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER and row["generated"] and
            digest==PINS[15][1]==row["source_sha256"]==build["bindings"]["15"]["source"]==
            frame["source_sha256"] and frame["external_calls"]==0,"takeover source binding")
    require((MARK,Q,MM_RATE,IM_RATE,LIQ_RATE)==(1_000_000,10_000,1000,2000,100),"terms")
    source = raw.decode("ascii")
    header, = [s for s in source.splitlines() if " remaining group " in s]
    fields = {"key"}|{word.split(":")[0] for word in header.split() if ":" in word}
    require({"activeLegs","oiLong","oiShort","rawBasisLong","rawBasisShort"}<=fields,
            "market layout")
    body = parse(source)
    fee_algebra()
    reports = []
    cases = {}
    for label,side,total,units,lock in (
            ("uncut long",1,10_000,10_000,500),
            ("cut long",1,15_001,12_001,400),
            ("cut short",2,15_001,12_001,40)):
        cases[label] = pair(project,body,fields,side,total,units,lock,label,reports)
    require({case["second"]["remaining"]==0 for case in cases.values()}=={True,False},
            "both full exits and restored surviving positions")
    require(all(c["admission_checked"] for c in reports),"pieces contracts")
    return dict(targets=TARGETS,scope=__doc__,contracts=reports,formal_equivalence=False,
                selectors={"15":dict(source_sha256=digest,targets=TARGETS,
                                     contracts=reports,cases=cases,market_fields=sorted(fields))})
