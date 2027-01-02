"""Audit/NoRug: bookedBy, paid, lost and lockLoss on the same position.

Use successful decoded-record relations already checked against generated
source. The booking for NoRug uses the market's *initial* total, even for
the second trader. A post position is matched by market and entryK only.
Prove the charge at the stores, fold it over a distinct group, and carry
the guarantee through done, entry and between with natural-number totals.

Assume the same Sane records, local frames, continued identities, settled
indices, product cuts and ordered lookups as current_no_rug. Time and reaping
preserve live owned records. The constructor proofs are conditional on these
transition facts. They do not derive Reached, EntryStep or VM behavior.
"""
import json
from types import SimpleNamespace

import z3 as z
from backing_invariants import MAX, least, prove, require, words
from current_backed import sub
from current_core import TAGS
from current_no_rug import relation
from current_trading import observe

LOCK = "NoRugText.LockStays"
GAINS = "NoRugText.GainsStayBacked"
ZERO = z.IntVal(0)


def amounts(prior,signed,same,after):
    # bookedBy is signed. Conversion to Nat precedes each of the
    # subtractions, including when an instruction removes the position.
    booked_by = z.If(same,prior,signed)
    booked = sub(booked_by,0)
    return dict(booked=booked,lock_loss=sub(0,booked_by),
                paid=sub(booked,after),lost=sub(prior,booked))


def lookup():
    # Sane gives at most one occupied row for this market. Lookup in
    # the post portfolio is independent of the previous slot and side.
    k,old = z.Ints("watched_market old_entry")
    ids,indices,gains,occupied = (z.IntVector(n,8) for n in
                                  ("markets","indices","gains","occupied"))
    hits = [z.And(a!=0,x==k) for a,x in zip(occupied,ids,strict=True)]
    count = z.Sum(*(z.If(hit,1,0) for hit in hits))
    same = z.Or(*(z.And(hit,old==idx) for hit,idx in zip(hits,indices,strict=True)))
    index = z.Sum(*(z.If(hit,idx,0) for hit,idx in zip(hits,indices,strict=True)))
    unpaid = z.Sum(*(z.If(hit,gain,0) for hit,gain in zip(hits,gains,strict=True)))
    sane = z.And(words(old,*indices,*gains),count<=1)
    prove(GAINS+" post lookup for bookedBy",sane,z.And(
          same==z.And(count==1,index==old),words(index,unpaid),
          z.Implies(count==0,unpaid==0)))
    prove(GAINS+" missing post row despite entry zero",z.And(sane,old==0,count==0),
          z.Not(same))


def booking(project,refs):
    # Interpret the pre-payment booking at the OLD aggregate. On the
    # walk this is the actual computation. On a trade it also defines
    # the counterfactual amount of Headline.booked for either side.
    a,b,ok = relation(project,"walk_call_book",refs)
    prior,owed,lock = (a["balances."+k] for k in ("gain","owed","lock"))
    rise,fall = a["rise"],a["fall"]
    dom = z.And(ok,prior<=owed,z.Or(rise==0,fall==0))
    signed = prior+least(rise,MAX-owed)-fall
    deficit = b["used"]+b["due"]
    # current_backed.rounded_result supplies floor(rawBasis * delta /
    # 10^10), with the negative magnitude rounded up. Its mathematical
    # value is unrestricted here. A flat position has no price result.
    side,rounded = z.Ints("old_side signed_floor")
    move = z.If(side==0,0,rounded)
    cap = MAX-z.If(prior>owed,prior,owed)
    result = z.If(move < -MAX,-MAX,least(move,cap))
    at_move = z.And(dom,0<=side,side<=2,rise==least(MAX,sub(move,0)),
                    fall==least(MAX,sub(0,move)))
    prove(LOCK+" PortfolioText.resultOf at the original aggregate",at_move,
          z.And(signed==prior+result,z.Implies(z.Or(side==0,rounded==0),
                z.And(rise==0,fall==0))))
    prove(LOCK+" signed booking before any payment",dom,z.And(
          b["gain"]==sub(signed,0),deficit==sub(0,signed),words(deficit),
          b["owed"]==owed-prior+b["gain"],b["lock"]==sub(lock,deficit)))
    entry,next_entry,present,after = z.Ints("old_entry post_entry present after_gain")
    same = z.And(present!=0,entry==next_entry)
    inputs = z.And(dom,words(entry,next_entry,present,after),present<=1,
                   z.Implies(present==0,after==0))
    out = amounts(prior,signed,same,after)
    debit = out["paid"]+out["lost"]
    prove(GAINS+" per-member debit",inputs,z.And(words(*out.values(),debit),
          prior<=after+debit,z.Implies(same,out["lock_loss"]==0)))
    prove(GAINS+" retained entry with unrealized loss",
          z.And(inputs,same,signed<0,after==prior),z.And(debit==0,out["lock_loss"]==0))
    prove(LOCK+" removed row uses a signed loss",z.And(inputs,present==0,signed<0),
          z.And(out["lost"]==prior,out["lock_loss"]==deficit))
    fields = dict(prior=prior,unpaid=after)
    spec = observe(project,"booked_position",4,
                   dict(old_entry=entry,new_entry=next_entry,present=present,
                        gain=b["gain"],deficit=deficit),fields,dict(fields,**out),
                   inputs,"NoRugText.bookedBy on a surviving or removed row")
    return spec,SimpleNamespace(a=a,b=b,domain=dom,inputs=inputs,prior=prior,owed=owed,
                                lock=lock,entry=entry,next_entry=next_entry,present=present,
                                rise=rise,fall=fall,after=after,out=out,debit=debit)


def walk(project,refs,w):
    # The initial 'entry' of the row-store contract is the settlement
    # index. A closed row contributes no gain. The liquidation and
    # refresh store proofs show that an unpaid residue is never erased.
    x,y,row = relation(project,"walk_call_row",refs)
    a,b,payment = relation(project,"gain_funds",refs)
    index,claim,paid = x["balances.entry"],a["claim"],a["paid"]
    closed = y["cleared"]==1
    step = z.And(w.inputs,row,payment,x["gone"]<=1,
          z.Implies(index==w.entry,z.And(w.rise==0,w.fall==0)),
          a["balances.outstanding"]==w.b["owed"],claim==w.b["gain"],
          x["balances.unpaid"]==claim-paid,z.Implies(closed,claim==paid),
          w.after==y["unpaid"],w.next_entry==y["entry"],w.present==z.If(closed,0,1))
    exact = z.And(w.out["booked"]==claim,w.out["paid"]==paid,
                  w.out["lost"]==sub(w.prior,claim),w.after==claim-paid)
    prove(GAINS+" walk booking, payment and row store",step,exact)
    prove(GAINS+" partial payment at unchanged entry",
          z.And(step,index==w.entry,paid>0,paid<claim),z.And(exact,w.out["lost"]==0))
    prove(GAINS+" changed entry and new gain",
          z.And(step,index!=w.entry,claim>w.prior,paid>0),exact)
    # Other members' amounts are unchanged and bounded by the debts
    # outside this claim. Collections and repayments only add funds.
    other,first,last = z.Ints("outside_claim initial_funds final_funds")
    member = z.Bool("claimant_in_group")
    earlier = other+z.If(member,w.prior,0)
    later = other+z.If(member,w.after,0)
    charged = z.If(member,w.debit,0)
    group = z.And(step,other>=0,w.prior+other<=w.owed,first>=0,
                  first<=a["balances.funds"],last>=b["funds"])
    prove(GAINS+" group with or without the claimant",group,
          least(first,earlier)<=least(last,later)+charged)


def lock_step(project,refs,w):
    # TradeText.Fill.result evaluates the seller after the buyer.
    # This can change the positive cap, but never a net lock loss.
    x,y,trade = relation(project,"trade_booking",refs)
    sequential = z.Int("owed_after_buyer")
    linked = z.And(w.domain,trade,words(sequential),w.prior<=sequential,
                   x["balances.unpaid"]==w.prior,x["balances.locked"]==w.lock,
                   x["won"]==least(w.rise,MAX-sequential),x["lost"]==w.fall)
    loss = w.lock-y["locked"]+y["debt"]
    prove(LOCK+" loss independent of booking order",linked,
          z.And(loss==w.b["used"]+w.b["due"],y["locked"]==w.b["lock"]))
    prove(LOCK+" distinct positive caps are possible",
          z.And(linked,y["unpaid"]!=w.b["gain"]),loss==0)

    a,b,clip = relation(project,"lock_floor",refs)
    post,floor = z.Ints("retained_lock minimum_margin")
    # Only same-side surviving, nondecreasing positions qualify. Under
    # Settles a modified position has the market's initial index. Equality
    # with the old entry forces a zero move by the signed index formula.
    moved = z.And(w.inputs,w.present==1,
                  z.Implies(w.entry==w.next_entry,z.And(w.rise==0,w.fall==0)),
                  clip,a["balances.locked"]==w.lock,a["loss"]==w.b["used"]+w.b["due"],
                  words(post),post>=b["locked"],0<=floor,floor<=a["margin"])
    prove(LOCK+" retained settled row",moved,z.And(a["loss"]==w.out["lock_loss"],
          least(w.lock,floor)<=least(post,floor)+w.out["lock_loss"]))
    # A framed position need not be settled at the current index.
    frame = z.And(w.inputs,w.present==1,w.entry==w.next_entry,w.after==w.prior)
    prove(LOCK+" frame and between",frame,z.And(w.out["lock_loss"]==0,w.debit==0))


def groups(project,refs,w):
    # Induct on a list of distinct portfolios. Absence of the old row
    # contributes neither paid nor lost, even if a new position opens.
    def inv(old,new,gone):
        return z.And(old>=0,new>=0,gone>=0,old<=new+gone)
    a,b,n = z.Ints("group_old group_new group_gone")
    prove(GAINS+" group nil",z.BoolVal(True),inv(0,0,0))
    prove(GAINS+" group cons bookedBy",z.And(inv(a,b,n),w.inputs),
          inv(a+w.prior,b+w.after,n+w.debit))
    added = z.Int("new_unpaid")
    prove(GAINS+" group cons no prior row",z.And(inv(a,b,n),added>=0),
          inv(a,b+added,n+sub(0,added)+sub(0,0)))
    # At joint settlement only the outstanding total is needed. In
    # particular the audit charge of the second trader need not equal
    # the machine's payout if the buyer changed the market headroom.
    x,y,paid = relation(project,"trade_joint_gains",refs)
    q,r,pots = relation(project,"gain_funds",refs)
    f,g = z.Ints("funds_before funds_after")
    joint = z.And(inv(a,b,n),paid,pots,q["balances.funds"]==x["funds"],
        q["balances.outstanding"]==x["balances.owed"],r["outstanding"]==y["owed"],
        q["claim"]==x["balances.left_gain"]+x["balances.right_gain"],
        b<=y["owed"],0<=f,f<=x["funds"],g>=r["funds"])
    prove(GAINS+" joint payment after group fold",joint,
          least(a,f)<=least(b,g)+n)
    # A pot operation or unchanged record preserves the lesser of the
    # prior funding and all outstanding gains. It may increase funding.
    total = z.Int("outstanding")
    prove(GAINS+" live pot or frame",z.And(inv(a,b,n),a<=total,f>=0,least(total,f)<=g),
          least(a,f)<=least(b,g)+n)


def history_steps(project,refs):
    # Tallied is defined by prepending an entry to a suffix. Charge is
    # lockLoss or sum (paid + lost) from the appropriate case above.
    # The market fund or the floor can be larger than a machine word.
    # The guarantee lies in a word even if the floor and market funds
    # do not. Sane bounds the distinct group's unpaid sum by totalPosPnl
    # and identifies the lock with the one matching position.
    total,unpaid,funds,lock,floor = z.Ints("total unpaid funds locked floor")
    prove("NoRug range of the two guarantees",
          z.And(words(total,lock),unpaid>=0,unpaid<=total,funds>=0,floor>=0),
          words(least(unpaid,funds),least(lock,floor)))
    # HistoryPath with no entries may contain any number of time and
    # reap steps. Live program-owned data is preserved at each. Lift
    # equality over the list of monitored portfolios and then the path.
    left,right,item = z.Ints("left_sum right_sum item")
    prove("NoRug between unchanged group cons",z.And(left==right,item>=0),
          left+item==right+item)
    start,middle,finish = (z.IntVector(label,3) for label in ("start","middle","finish"))
    kept = z.And(*(z.And(a==b,b==c) for a,b,c in zip(start,middle,finish,strict=True)))
    prove("NoRug between composition on live records",kept,z.And(
          least(start[0],start[1])==least(finish[0],finish[1]),
          least(start[2],floor)==least(finish[2],floor)))
    before,after,end,charge,n = z.Ints("present next_present terminal charge suffix_tally")
    domain = z.And(words(before,after,end),n>=0,charge>=0)
    def guarantee(first,last,gone):
        return first<=last+gone
    prove("NoRug Tallied.done",domain,guarantee(before,before,0))
    suffix = z.And(domain,guarantee(after,end,n))
    prove("NoRug Tallied.between time and reaping",z.And(suffix,before==after),
          guarantee(before,end,n))
    prove("NoRug Tallied.entry",z.And(suffix,guarantee(before,after,charge)),
          guarantee(before,end,charge+n))

    # Compare with the forward residual used by current_no_rug, including
    # natural totals strictly larger than the largest possible guarantee.
    initial = z.Int("first_guarantee")
    gone = least(n,MAX)
    remaining = sub(initial,n)
    total = least(n+charge,MAX)
    kept = sub(initial,n+charge)
    prefix = z.And(words(initial),n>=0,charge>=0)
    prove("NoRug unbounded sum and residual",prefix,z.And(
          total==least(gone+least(charge,MAX),MAX),kept==sub(initial,total),
          kept==sub(remaining,least(charge,MAX))))
    a,b,accepted = relation(project,"tallied",refs)
    same = z.And(prefix,accepted,a["spent"]==least(charge,MAX),
                 a["balances.kept"]==remaining,a["balances.present"]==before,
                 a["after"]==after)
    prove("NoRug same Tallied residual",same,z.And(
          b["kept"]==kept,b["present"]==after,guarantee(initial,after,n+charge)))
    prove("NoRug tally over one word",z.And(same,n>MAX,charge>MAX),
          z.And(kept==0,total==MAX))
    return observe(project,"booked_tally",4,dict(initial=initial,charge=least(charge,MAX)),
                   dict(spent=gone,remaining=remaining),dict(spent=total,remaining=kept),
                   prefix,"NoRugText.Tallied exact natural charge")


def verify(project,history):
    refs = {}
    lookup()
    position,w = booking(project,refs)
    walk(project,refs,w)
    lock_step(project,refs,w)
    groups(project,refs,w)
    tally = history_steps(project,refs)
    # Require the checked source projections, including both native
    # payment relations and the stored-row relation for 10 and 12.
    sources = {}
    for name in ("walk_call","equity","lock","lending","no_rug"):
        report = json.loads((project/("current-"+name+".json")).read_bytes())
        if name=="no_rug":
            require(report["source_sha256"]=={str(k):history["selectors"][str(k)]["source_sha256"]
                                              for k in TAGS},"NoRug source binding")
        specs = report.get("contracts",[])
        if name=="equity":
            specs = [v for s in report["selectors"].values() for v in s["contracts"]]
        for spec in specs:
            file = spec["file"]
            if file in refs:
                require(refs[file]==spec["sha256"] and spec["verification"]["status"]=="proved",
                        "bookedBy relation changed "+file)
                sources.setdefault(file,[]).append(name)
    require(set(sources)==set(refs),"missing booking relations "+str(set(refs)-set(sources)))
    return dict(scope=__doc__,targets=[LOCK,GAINS],contracts=[position,tally],
                relations=refs,uses=sources,history_proved=False,formal_equivalence=False)
