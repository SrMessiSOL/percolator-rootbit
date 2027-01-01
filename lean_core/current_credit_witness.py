"""Credit and proportional locks on the generated trade and takeover paths.

For credit, prove the arithmetic base and extension for a finite sum
using Sane's bound on total unpaid gains. Bind a positive instance to
the full two-fill Op 11 body with a third market carrying two unpaid
gains. Both sides need credit, and the gain split can also cause refusal.
For locks, replay the successive Op 15 calls of current_pieces. Check the
floor for every surviving same-market, same-side position of both roles.
The index is unchanged in these examples, so the booked loss is zero.

Assume the loaded ABI, Sane, vault coverage, authorized distinct roles
and the word semantics of current_offer_witness. The sum argument is
arithmetic, not a proof that every account scan enumerates the right
positions. The executions cover these families, not unrestricted calls,
all deployments or history.
"""
from hashlib import sha256
import json

import z3 as z
from backing_invariants import MAX, prove, require
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_offer_witness import (
    MARK, PRICE, Q, MM, IM, initial, native, parse, portfolio, position, trade_input,
)
from current_pieces import SIDES, BOOK, start, execute, hit, leg, cash
from source_offer import PINS

CREDIT = "TradeText.CreditIsThere"
LOCK = "Headline.LockStaysWithUnits"
TRUE = z.BoolVal(True)


def sum_laws():
    # For a list prefix with unpaid sum g and credit sum p maintain
    # p * owed <= g * cap, where cap = min (funds m) owed. Membership
    # and distinctness are used via Sane to bound the whole list by owed.
    # For an inactive market, or zero owed, every share is zero.
    p,q,g,h,d,c,f = z.Reals("sum_credit next_credit sum_gain next_gain owed cap funds")
    prove("Credit empty prefix",z.And(d>=0,c>=0),0*d<=0*c,"QF_NRA")
    prove("Credit zero shares",z.And(p==0,q==0,f>=0),p+q<=f,"QF_NRA")
    # The floor is exactly the integer satisfying the two product bounds.
    # Its lower product bound alone suffices for the induction step.
    prove("Credit prefix extension",z.And(d>0,c>=0,p*d<=g*c,q*d<=h*c),
          (p+q)*d<=(g+h)*c,"QF_NRA")
    prove("Credit final sum",z.And(d>0,c>=0,c<=f,0<=g,g<=d,p*d<=g*c),
          p<=f,"QF_NRA")


def credit(project,body):
    e = initial(11,3)
    portfolio(e,"bid",43,1300,2,MM)
    portfolio(e,"ask",44,300,1,MM)
    # The third market has no open units. Both portfolios retain a flat
    # position because it still owes each a positive unpaid gain.
    a,b = z.Ints("unpaid_a unpaid_b")
    owed = 2000
    domain = z.And(a>0,b>0,a+b<=owed)
    e.update({"book3.totalPosPnl":owed,"book3.realizedPool":400,
              "book3.insurance":600,"book3.maxFrontBps":5000})
    offset = 136+96*6
    for role,gain in (("bid",a),("ask",b)):
        row = position(3,0,0)[:6]+[0,0,gain,0,0,0]
        for j,word in enumerate(row):
            e[role,offset+8*j] = word
    machine = trade_input(e,[(1,1,Q,0),(0,0,Q,PRICE),(0,0,0,0)])
    ok = machine.run(body)
    result = machine.e
    # Positions.funds and TradeText.share, for one active market.
    pool,buffer,lent,rate = (e["book3."+k] for k in
                             ("realizedPool","insurance","insFronted","maxFrontBps"))
    room = max(0,min(buffer+lent,MAX)*rate//10000-lent)
    funds = pool+min(buffer,room)
    require(funds==700 and e["book3.status"]==0 and (MARK,Q,IM,MM,PRICE)==
            (1_000_000,10_000,2000,1000,1_050_000),"credit example terms")
    left,right = a*min(funds,owed)/owed,b*min(funds,owed)/owed
    # Credit is computed before the final margin gates, even when one
    # of those gates will refuse the transaction.
    ca,cb = result["st_credT"],result["st_credM"]
    prove(CREDIT+" generated share and sum",domain,z.And(ca==left,cb==right,ca+cb<=funds))
    paid_a,paid_b = cash(result,"bid"),cash(result,"ask")
    enough = z.And(1700+left>=IM,1700+right>=IM)
    prove(CREDIT+" exact admission in this family",domain,ok==enough)
    prove(CREDIT+" success requires both credits",z.And(domain,ok),
          z.And(paid_a==1700,paid_b==1700,paid_a<IM,paid_b<IM,
                result["bid.locked"]==MM,result["ask.locked"]==MM,
                result["bid.im"]==IM,result["ask.im"]==IM,
                *(result[r,offset+8*j]==e[r,offset+8*j] for r in ("bid","ask") for j in range(12))))
    prove(CREDIT+" symmetric split",z.And(domain,a==1000,b==1000),
          z.And(ok,ca==350,cb==350))
    prove(CREDIT+" one short at fixed total",z.And(domain,a==857,b==1143),
          z.And(z.Not(ok),ca==299,cb>=300))
    return native(project,"credit_witness_trade",3,
                  dict(gain_a=a,gain_b=b,share_a=left,share_b=right),
                  dict(paid_a=cash(e,"bid"),paid_b=cash(e,"ask"),credit_a=0,credit_b=0),
                  dict(paid_a=paid_a,paid_b=paid_b,credit_a=ca,credit_b=cb),domain,ok,CREDIT)


def locks(project,source):
    # From the proportional fee cap deduce the lower bound before
    # clipping to the new maintenance margin. No booked loss here.
    u,v,l,f,q = z.Reals("old_raw new_raw old_lock charged rounded")
    prove(LOCK+" fee leaves the proportional lock",
          z.And(u>0,v>0,v<=u,f*u<=l*(u-v),q*u<=l*v),q<=l-f,"QF_NRA")
    body = parse(source)
    header, = [s for s in source.splitlines() if " remaining group " in s]
    fields = {word.split(":")[0] for word in header.split() if ":" in word}
    reports = []
    growing,shrinking,capped = 0,0,0
    for side,total,units,lock in ((1,10000,10000,500),(1,15001,12001,400),(2,15001,12001,40)):
        before = start(fields,side,total,units,lock)
        for request in (1003,MAX):
            terms = hit(before,side,request)
            fee = min(terms["value_fee"],terms["lock_share"])
            ok,after = execute(body,before,request)
            label = f"{LOCK} {SIDES[side]} {total} request {request}"
            prove(label+" successful",TRUE,ok)
            for role in ("loser","taker"):
                old,new = leg(before,role,48),leg(after,role,48)
                if old==0 or new==0:
                    continue
                require(leg(before,role,0)==leg(after,role,0)==1+256*side and
                        all(leg(before,role,j)==leg(after,role,j) for j in (8,16,24,32,40)),
                        "different market or side")
                # Headline.booked = posPnl + result. With no unpaid gain
                # and entryK equal to the current index both terms vanish.
                require(leg(before,role,64)==0 and
                        leg(before,role,56)==before[BOOK+"k"+SIDES[side]],"booked loss")
                prior,actual = leg(before,role,88),leg(after,role,88)
                margin = leg(after,role,72)
                proportional = prior*new//old
                lower = min(margin,proportional)
                require(lower<=actual<=margin and lower>0,"proportional lock")
                if role=="loser":
                    require(new<old and fee*old<=prior*(old-new) and
                            proportional*old<=prior*new and proportional<=prior-fee,
                            "fee bound on remaining units")
                else:
                    require(new>old and actual==margin,"new taker units fully maintained")
                growing += int(new>old)
                shrinking += int(new<old)
                capped += int(proportional>margin)
                reports.append(native(project,"credit_witness_lock",3,
                    dict(units=old,remaining=new,margin=margin,quotient=proportional,
                         incoming=fee if role=="taker" else 0,outgoing=fee if role=="loser" else 0),
                    dict(locked=prior,free=before[role+".cash"],minimum=0),
                    dict(locked=actual,free=after[role+".cash"],minimum=lower),
                    TRUE,ok,label+" "+role))
            before = after
    require(growing and shrinking and capped,"nontrivial proportional and capped locks")
    return reports


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER,"credit and locks build")
    sum_laws()
    cases,contracts = {},[]
    for tag in (11,15):
        key = str(tag)
        row = rows[key]
        data = (project/row["output"]).read_bytes()
        frame = history["selectors"][key]
        digest = sha256(data).hexdigest()
        require(row["generated"] and digest==PINS[tag][1]==row["source_sha256"]==
                build["bindings"][key]["source"]==frame["source_sha256"] and
                frame["external_calls"]==0,"credit and locks source")
        source = data.decode("ascii")
        reports = [credit(project,parse(source))] if tag==11 else locks(project,source)
        cases[key] = dict(source_sha256=digest,contracts=reports)
        contracts.extend(reports)
    return dict(targets=[CREDIT,LOCK],scope=__doc__,selectors=cases,
                contracts=contracts,formal_equivalence=False)
