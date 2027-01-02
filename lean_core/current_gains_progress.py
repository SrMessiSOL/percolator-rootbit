"""Refresh fixed points, gain progress and the local CoveredByGains cases.

For a successful refresh in a sane DEX compare the decoded account writes
to Positions.UpToDate in both directions. Check gain progress on active
markets using the finite support sums of Proofs.Lent.Balanced. Use this
initial history lemma to derive the capacity to pay.
Prove its refresh step, the uncapped booking bound, the two rounds' money
identity and the zero-gain consequence when all traders are up to date.

EveryGainBecomesCash here is arithmetic induction on the two rounds. It
uses all distinct traders, the audit's LossesFit, PaysOwnLosses, finite
vault and cap hypotheses, and the decoded OneOfThemWorks argument. Initial
Sane, VaultCovers and Lent.Balanced from the indicated reachability paths,
preservation of the global record predicates, and realizing the unsigned
calls in one slot remain premises. CoveredByGains covers refresh, closure
and the losing row of a takeover. Other call cases are not inferred here.

Assume correctly decoded, distinct records and visits, stable lookup, the
clock, typed arithmetic, exact wide quotients, physical stores and framing
as in current_walk_witness and current_offer_call. No verification of
arbitrary histories, compiler equivalence, SVM or ELF is claimed.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
import current_walk_call as call
from current_walk_witness import at, post, maximum, DEN
from rootbit_observations import observations
from source_market import fits
from source_offer import PINS as OFFERS
from source_thin_lock import margin_bounds
import source_walk as walk
from source_walk_close import Fragment
from walk_call_composition import Builder

Z = z.IntVal(0)
v = z.Int


def compare(project,name,n,inputs,before,after,domain,label,guard=None):
    def fields(row):
        return {"balances."+k:x for k,x in row.items()}
    return observations(project,"progress_"+name,n,
        {**inputs,"balances.key":Z,**fields(before)},fields(after),None,
        domain if guard is None else z.And(domain,guard),label,
        admission=None if guard is None else (domain,guard))


def payable(status,pool,cross,lent,ceiling,owed,gain):
    funds = pool + least(cross,walk.excess(ceiling,lent))
    return z.If(status!=0,0,z.If(owed<=funds,gain,walk.excess(pool,owed-gain)))


def quiet(project,rules):
    # Sane excludes a flat row with no gain. Settled fixes each nonflat
    # entry and both cached margins; the generated flat case reuses the old
    # entry, has zero units and computes both margins as zero.
    gain,owed,locked = z.Ints("gain owed locked")
    book,b = at(rules,"book",gain=gain,owed=owed,locked=locked,rise=Z,fall=Z)
    prove("UpToDate settled booking",z.And(words(gain,owed,locked),gain<=owed),
          z.And(book,b["gain"]==gain,b["owed"]==owed,b["used"]==0,
                b["lock"]==locked,b["due"]==0))
    pool,cross,lent,ceiling,status = z.Ints("pool cross lent ceiling status")
    collect,c = at(rules,"collect",pool=pool,cross=cross,lent=lent,used=Z)
    prove("UpToDate no collection",words(pool,cross,lent),
          z.And(collect,c["pool"]==pool,c["cross"]==cross,c["lent"]==lent))
    inputs = z.And(words(pool,cross,lent,ceiling,gain,owed),gain<=owed,fits(status,1))
    accepts,p = at(rules,"pay",pool=pool,cross=cross,lent=lent,ceiling_high=Z,
                   ceiling_low=ceiling,status=status,gain=gain,owed=owed)
    before = dict(pool=pool,cross=cross,lent=lent,owed=owed,gain=gain,paid=Z)
    same = z.And(*(p[k]==x for k,x in before.items()))
    amount = payable(status,pool,cross,lent,ceiling,owed,gain)
    # Only a successful refresh is quantified. No vault-size premise
    # occurs in PortfolioText.UpToDateMeansNothingToDo.
    prove("UpToDate payable fixed point",z.And(inputs,accepts),
          z.And(p["paid"]==amount,same==(amount==0),
                p["cross"]+p["lent"]==cross+lent,
                payable(status,p["pool"],p["cross"],p["lent"],ceiling,
                        p["owed"],p["gain"])==0))
    # If the second visit collects debt after paying, there was no gain
    # to begin with. Its payable remains zero even in the new pool.
    prove("UpToDate zero gain after collection",z.And(inputs,gain==0),amount==0)
    return compare(project,"quiet",4,dict(state=status,ceiling=ceiling),
                   before,p,inputs,"PortfolioText quiet payment",z.And(accepts,same))


def fixed_row(rules):
    side,units,entry,index,gain,mm,im,locked = z.Ints("side units entry index gain mm im locked")
    cap = v("cap")
    settled = z.And(fits(side,1),words(units,entry,index,gain,mm,im,locked,cap),
        z.Implies(side!=0,entry==index),z.Implies(side==0,z.And(
            units==0,mm==0,im==0,gain>0)),locked<=mm,z.Or(cap==0,locked==mm))
    free = v("free")
    look,l = at(rules,"look",left=locked,mm=mm,paid=Z,due=Z,free=free,debt=Z)
    prove("UpToDate no release or debt",z.And(settled,free==cap),
          z.And(look,l["free"]==cap,l["kept"]==locked,l["debt"]==0))
    gate,g = at(rules,"gate",free=cap,total=Z)
    # For a successful call the refresh guard is also automatic at MAX
    # when debt is zero.
    prove("UpToDate zero-debt gate",words(cap),z.And(gate,g["spare"]==cap))
    pool,cross,lent = z.Ints("pool cross lent")
    step,s = at(rules,"step",due=Z,kept=locked,mm=mm,free=cap,spare=cap,
                pool=pool,cross=cross,lent=lent)
    row,r = at(rules,"row",gone=Z,side=side,units=units,
              index=z.If(side==0,entry,index),unpaid=gain,mm=mm,im=im,lock=s["lock"])
    prove("UpToDate no row or market change",z.And(settled,words(pool,cross,lent)),z.And(
        step,row,s["free"]==cap,s["spare"]==cap,s["lock"]==locked,
        s["pool"]==pool,s["cross"]==cross,s["lent"]==lent,
        r["cleared"]==0,r["entry"]==entry,r["mm"]==mm,r["im"]==im,
        r["lock"]==locked,r["unpaid"]==gain))

    # Conversely, an unchanged occupied row was not cleared. The
    # successful store copies the computed index, margins and bounded
    # lock. Recover zero movement, then no payment from the unchanged
    # gain using quiet's booking and payment identities.
    cached_mm,cached_im,old_lock,old_gain,stored = z.Ints(
        "cached_mm cached_im old_lock old_gain stored_lock")
    rr,after = at(rules,"row",gone=Z,side=side,units=units,
        index=z.If(side==0,entry,index),unpaid=gain,mm=mm,im=im,lock=stored)
    unchanged = z.And(fits(side,1),words(units,index,entry,gain,mm,im,stored,
                      old_lock,old_gain,cached_mm,cached_im),stored<=mm,rr,
        after["cleared"]==0,after["entry"]==entry,after["mm"]==cached_mm,
        after["im"]==cached_im,after["lock"]==old_lock,after["unpaid"]==old_gain)
    prove("SameAccounts implies Settled and clipped locks",unchanged,z.And(
        z.Implies(side!=0,entry==index),cached_mm==mm,cached_im==im,
        old_lock<=cached_mm,gain==old_gain))


def allocation(project,rules):
    free,spare,kept,mm,due,pool,cross,lent = z.Ints("free spare kept mm due pool cross lent")
    step = post(rules,"step")
    domain = z.And(rules["step"][1],rules["step"][2])
    lack = mm-kept
    prove("Refresh exact ordered fill",domain,z.And(
        step["spare"]==walk.excess(spare,lack),step["lock"]==kept+least(spare,lack),
        step["lock"]<=mm,z.Implies(step["spare"]>0,step["lock"]==mm),
        step["free"]==free-least(free,due),
        step["pool"]+step["cross"]==pool+cross+least(free,due),
        step["cross"]+step["lent"]==cross+lent))
    # Residual spare after visiting the eight slots, padded by zeros.
    # If it is positive then every prefix has positive outgoing spare.
    funds = v("initial_spare")
    needs = z.IntVector("need",8)
    facts = words(funds,*needs)
    left = funds
    enough = []
    for i,want in enumerate(needs):
        prior = left
        enough.append(prior>=want)
        left = walk.excess(left,want)
        prove("Refresh fills prefix "+str(i),facts,z.And(
            left==walk.excess(funds,z.Sum(needs[:i+1])),left<=prior,
            z.Implies(left>0,prior>=want)))
    terminal = post(rules,"totals")
    actual = z.substitute(terminal["capital"],(spare,left))
    full = z.Or(funds==0,z.And(*(x==0 for x in needs)))
    prove("PortfolioText capital fixed iff no fill possible",facts,z.And(
        (actual==funds)==full,z.Implies(actual>0,z.And(*enough))))
    # With unchanged rows SumsExact gives the pre-header. The emitted
    # terminal also keeps the bankrupt word, including nonzero values.
    total_domain = z.And(rules["totals"][1],rules["totals"][2])
    prove("Refresh writes exact header",total_domain,z.And(
        terminal["bankrupt"]==v("old_bankrupt"),
        *(terminal[key]==z.Sum(z.IntVector("column_"+str(offset),8))
          for key,offset in (("mm",208),("im",216),("locked",224)))))
    return compare(project,"allocation",1,{f"d{i}":x for i,x in enumerate(needs)},
        dict(capital=funds),dict(capital=actual),facts,
        "PortfolioText fixed capital",actual==funds)


def balanced():
    # Proofs.Lent.room is scaled pool minus lent minus totalPosPnl,
    # less the two nonnegative price remainders. At a settled position
    # the unbooked term is exactly zero, including the flat case.
    raw,index,entry = z.Reals("raw index entry")
    prove("All settled indices contribute zero to dues",
        z.Or(raw==0,index==entry),raw*(index-entry)==0,"QF_NRA")
    pool,lent,owed,carry = z.Ints("pool lent owed carry")
    room = DEN*(pool-lent-owed)-carry
    # NoGainCap for a complete list of distinct traders. Sum positive
    # and negative *unclipped* floors separately. The negative part is
    # bounded by each old unpaid gain, own lock and shortBy. LossesFit
    # makes this exactly the loss recorded by the first refresh.
    move,prior,lock = z.Ints("signed_move previous_gain old_lock")
    change = move/DEN
    short = walk.excess(maximum(0,-prior-change),lock)
    prove("EveryGain per-leg uncapped loss bound",z.And(
        words(prior,lock),change>=-MAX),z.And(
        DEN*change<=move,maximum(-change,0)<=prior+lock+short))
    capital,locks,shorts,held,money = z.Ints("capital locks shorts held money")
    plus,minus,dues,vault = z.Ints("positive negative dues vault")
    initial = z.And(words(pool,lent,owed,vault),carry>=0,vault<MAX,owed+vault<=MAX,
        capital>=0,locks>=0,shorts>=0,held>=0,plus>=0,minus>=0,
        money==capital+locks,pool+money<=vault,held<=owed,shorts<=capital,
        minus<=held+locks+shorts,DEN*(plus-minus)<=dues,dues<=room)
    prove("EveryGain Balanced and PaysOwnLosses imply NoGainCap",initial,
          z.And(plus<=vault,owed+plus<=MAX))

    # This is the refresh induction step for the same market. No other
    # trader's index or entry changes. The next portfolio's positive
    # result therefore still fits below the remaining cap.
    # Net the old claim before splitting into positive and negative
    # parts, exactly as proved on the emitted booking in first_round.
    # Their difference alone would allow a spurious simultaneous debit
    # and credit, violating headroom even when the net balance is right.
    profit = maximum(0,prior+change)
    loss = maximum(0,-prior-change)
    paid,p2,l2,o2 = z.Ints("paid p2 l2 o2")
    terms = z.And(words(pool,lent,owed,prior,profit,loss,paid,p2,l2,o2),
        carry>=0,dues<=room,change>=-MAX,plus>=maximum(0,change),owed+plus<=MAX,
        o2+prior+paid==owed+profit,
        p2-l2==pool-lent+loss-paid)
    prove("EveryGain refresh keeps balance and remaining headroom",terms,z.And(
        dues-move<=DEN*(p2-l2-o2)-carry,
        o2+plus-maximum(0,change)<=MAX))
    # After the last outstanding open term has been removed, the
    # balance inequality alone covers every claim, without new advances.
    covered = z.And(words(pool,lent,owed),carry>=0,0<=room,z.Or(pool==0,lent==0))
    prove("AllUpToDate pool covers every gain",covered,z.And(owed<=pool,lent==0))
    return covered


def settled(project,rules):
    covered = balanced()
    pool,lent,owed,cross,ceiling,gain = z.Ints("pool lent owed cross ceiling gain")
    domain = z.And(covered,words(gain,cross,ceiling),gain<=owed)
    amount = payable(Z,pool,cross,lent,ceiling,owed,gain)
    # AllUpToDate uses natural payable, even on a chain whose vault is
    # not assumed bounded. Only the constructed second round needs the
    # checked funding addition to fit.
    prove("AllUpToDateOwesNoGain",z.And(domain,amount==0),gain==0)
    executable = z.And(domain,pool+cross<MAX)
    accepts,p = at(rules,"pay",pool=pool,cross=cross,lent=lent,ceiling_high=Z,
        ceiling_low=ceiling,status=Z,gain=gain,owed=owed)
    prove("EveryGain second payment preserves capacity",executable,z.And(
        accepts,p["paid"]==gain,p["gain"]==0,p["pool"]>=p["owed"],p["lent"]==0,
        p["cross"]==cross))
    # Lift the actual payment to every prefix of one portfolio. Locks
    # are already clipped and the current indices generate no new debt.
    capital,earlier,locked,margin = z.Ints("capital earlier locked margin")
    look,l = at(rules,"look",left=locked,mm=margin,paid=p["paid"],
        due=Z,free=capital+earlier,debt=Z)
    prefix = z.And(executable,words(capital,earlier,locked,margin),locked<=margin,
                   capital+earlier+pool<MAX)
    prove("EveryGain actual second-round cash prefix",prefix,z.And(
        look,l["free"]==capital+earlier+gain,l["debt"]==0,l["kept"]==locked,
        earlier+p["paid"]==earlier+gain))
    row,r = at(rules,"row",gone=Z,side=v("side"),units=v("units"),index=v("index"),
        unpaid=p["gain"],mm=margin,im=v("im"),lock=v("new_lock"))
    prove("EveryGain no residual claim or directional erasure",z.And(
        prefix,fits(v("side"),1),words(v("units"),v("index"),v("im"),v("new_lock"))),
        z.And(row,r["unpaid"]==0,z.Implies(v("side")!=0,z.And(
            r["cleared"]==0,r["entry"]==v("index"),r["mm"]==margin,r["im"]==v("im")))))
    return compare(project,"settled",4,dict(claim=gain),
        dict(owed=owed,pool=pool,lent=lent,paid=Z),
        {k:p[k] for k in ("owed","pool","lent","paid")},executable,
        "Headline settled gain paid in full")


def first_round(project,rules):
    gain,owed,locked,rise,fall,pool,cross,lent,ceiling = z.Ints(
        "gain owed locked rise fall pool cross lent ceiling")
    # LossesFit and the headroom induction let us use the actual signed
    # floor. A negative move fits even when its magnitude is exactly MAX.
    change = rise-fall
    facts = z.And(words(gain,owed,locked,rise,fall,pool,cross,lent,ceiling),
        gain<=owed,z.Or(rise==0,fall==0),rise+owed<=MAX,pool+cross<MAX)
    b = post(rules,"book")
    issued = maximum(0,gain+change)
    loss = maximum(0,-gain-change)
    prove("EveryGain first booking",facts,z.And(rules["book"][2],
        b["gain"]==issued,b["used"]+b["due"]==loss,b["lock"]+b["used"]==locked,
        b["owed"]+gain==owed+issued))
    # Pool and cross here are post-collection, as in the witness proof.
    accepts,p = at(rules,"pay",gain=b["gain"],owed=b["owed"],pool=pool,cross=cross,
                   lent=lent,status=Z,ceiling_high=Z,ceiling_low=ceiling)
    prove("EveryGain first payment and market balance",facts,z.And(
        accepts,p["owed"]+gain+p["paid"]==owed+issued,
        p["gain"]+p["paid"]==issued,p["pool"]-p["lent"]==pool-lent-p["paid"]))
    used = v("used")
    collect = post(rules,"collect")
    prove("EveryGain collection changes pool minus lent",z.And(
        rules["collect"][1],rules["collect"][2]),
        collect["pool"]-collect["lent"]==pool-lent+used)
    step = post(rules,"step")
    prove("EveryGain self-funded debt changes pool minus lent",z.And(
        rules["step"][1],rules["step"][2],v("free")>=v("due")),
        step["pool"]-step["lent"]==pool-lent+v("due"))
    return compare(project,"round",2,dict(previous=gain,booked=issued,amount=p["paid"]),
        dict(owed=owed,waiting=Z,paid=Z),dict(owed=p["owed"],waiting=p["gain"],paid=p["paid"]),
        facts,"Headline first refresh retains precisely the unpaid part")


def rounds(rules):
    # Natural totals over all visited rows. The local book/collect/pay
    # identities have no carry loss, and the second pass uses oldest first.
    cap,locks,used,kept,released,loss,debt = z.Ints("cap locks used kept released loss debt")
    gains,paid,waiting,filled = z.Ints("gains paid waiting filled")
    free = cap+released+paid
    positive = [cap,locks,used,kept,released,loss,debt,gains,paid,waiting,filled]
    old = z.Int("older_debts")
    due = z.Int("row_debt")
    pre = z.And(*(x>=0 for x in positive),free<MAX,locks==used+kept+released,
        loss==used+debt,gains==paid+waiting,debt<=cap)
    gate,g = at(rules,"gate",free=free,total=debt)
    prove("EveryGain PaysOwnLosses excludes every shortfall",
          z.And(pre,old>=0,due>=0,old+due<=debt),
          z.And(gate,g["spare"]==free-debt,free-old>=due))
    # Filling the locks is an internal transfer. On the first round
    # original worth = cash afterwards + claims still waiting. A second
    # round at the same indices has no further price result or loss.
    capital = g["spare"]-filled
    after = capital+kept+filled
    worth = cap+locks+gains-loss
    prove("EveryGain first refresh worth",z.And(pre,filled<=free-debt),
          z.And(capital>=0,after+waiting==worth))
    # Sum the second-round prefix equality. Waiting claims are now
    # bounded by the sum of their distinct market pools. VaultCovers
    # on the portfolio plus these markets bounds the next carry.
    pools,vault,topup = z.Ints("pools vault second_fill")
    next_free = capital+waiting
    next_gate,next_state = at(rules,"gate",free=next_free,total=Z)
    second = z.And(pre,filled<=free-debt,waiting<=pools,after+pools<=vault,
                   words(vault),vault<MAX,0<=topup,topup<=next_free)
    next_capital = next_state["spare"]-topup
    final_locks = kept+filled+topup
    prove("EveryGain two rounds cash",second,z.And(next_gate,
          next_capital>=0,next_capital+final_locks==worth))
    # One call per trader in round one followed by round two. No
    # further call or synchronization is required between these passes.
    n,done,calls = z.Ints("traders done calls")
    for phase in (0,1):
        prove("EveryGain round "+str(phase+1)+" call bound",
              z.And(done>=0,done<n,0<=calls,calls<=phase*n+done),
              z.And(calls+1<=phase*n+done+1,calls+1<=2*n))


def covered(project,rules,lines):
    # The 10 survivor rule has a zero close flag. In 12 obtain the
    # clearing decision from the increment and the actual row stores.
    margin_bounds(lines)
    side,missing,lock,unpaid,status,mark,now,last,age,limit,buffer,n = z.Ints(
        "side missing lock unpaid status mark now last age threshold buffer n")
    trigger = post(rules,"trigger")
    inputs = dict(rules["close"][0])
    inputs["attempt"] = trigger["attempt"]
    accepted,after = at(rules,"close",**inputs)
    goes = call.bit(after["closed"]>n)
    row,stored = at(rules,"row",gone=goes,side=side,units=v("units"),
        index=v("index"),unpaid=unpaid,mm=v("mm"),im=v("im"),lock=lock)
    happened = z.And(rules["trigger"][1],rules["trigger"][2],accepted,side!=0)
    thin = z.And(missing==0,unpaid==0,z.Or(lock==0,lock<limit),
                 status==0,mark>0,now<=last+age)
    prove("CoveredByGains only a broke or spent directional row clears",happened,z.And(
        row,stored["cleared"]==goes,(goes==1)==z.Or(missing>0,z.And(thin,buffer+lock>0))))
    # For each directional member, every other shortBy is either
    # older or later. Own money uses signed subtraction of those debts.
    capital,older,later,credit,booked,old,mm,paid = z.Ints(
        "capital older later other_credit booked old_lock mm paid")
    loss = maximum(0,-booked)
    owed = walk.excess(loss,old)
    left = walk.excess(old,loss)
    kept = least(left,mm)
    free = capital+credit+left-kept+paid
    debt = older+owed+later
    own = capital-older-later+old+booked
    miss = walk.excess(owed,walk.excess(free,older))
    close,gate = at(rules,"gate",free=free,total=debt)
    sane = z.And(words(capital,old,mm,paid,limit),older>=0,later>=0,credit>=0,
                 mm>0,paid<=maximum(booked,0),close)
    prove("CoveredByGains broke has negative ownMoney",z.And(sane,miss>0),own<0)
    # The source fee and margin cuts in margin_bounds use CoversFiveMoves.
    # A spent lock has no waiting gain and the generated gate leaves no
    # positive aggregate surplus, even on a saturated debt count.
    spent = z.And(sane,miss==0,paid==maximum(booked,0),
                  z.Or(kept==0,kept<limit),5*limit<=mm)
    prove("CoveredByGains spent below three fifths",spent,
          z.And(free<=debt,gate["spare"]==0,own<=kept,5*own<3*mm))
    return compare(project,"covered",1,dict(missing=missing,stake=lock,unpaid=unpaid,
        state=status,price=mark,elapsed=walk.excess(now,last),age=age,
        threshold=limit,buffer=buffer),dict(gone=Z),dict(gone=stored["cleared"]),
        happened,"Headline.CoveredByGains directional close")


def takeover(project,source):
    # The unique requested loser row, with the losing portfolio settled
    # in the preceding traversal. Other portfolios are not modeled here.
    raw = [s.strip() for s in source.splitlines()]
    require(raw[16]=="require taker.holder == owner.key else 51" and raw[22:25]==[
        "let input_capL:u64 = loser.cash","let input_lockL:u64 = loser.locked",
        "let input_mmL:u64 = loser.mm"] and raw[35]=="var st_gains:u64 = 0" and
        raw[86:88]==["let arg1:u64 = st_slot","let arg2:u64 = st_gains"] and
        raw[168]=="read_30 = load64(loser, row1 + 64)" and raw[781]=="st_gains = fn2_calc149"
        and raw[790]=="require covered1 == used1 else 35" and
        raw[909:913]==[f"let step_read_{k}:u64 = load64(loser, step_row_1 + {at})"
                       for k,at in zip(range(38,42),range(64,96,8))],"takeover input frame")
    lines = [re.sub(r" else [0-9]+$"," else 34",s).replace("step_","").replace("fn2_calc","calc")
             for s in raw]
    units,index,mm,im,entry,cached,old_im,stake,cash = z.Ints(
        "units index mm im entry cached old_im stake cash")
    env = {57:units,52:index,77:mm,87:im,"read_29":entry,"read_31":cached,
           "read_32":old_im,"read_33":stake,"read_1":cash}
    settled = Fragment(lines[508:524],env)
    prove("CoveredByGains takeover settled losing positions",
        z.And(words(*env.values()),settled.ok),
        z.And(z.Or(units==0,index==entry),cached==mm,old_im==im,stake<=mm))

    # The counted gains use the active byte and exact Young condition.
    # Since every entry is settled there is no negative booked result
    # or shortBy in the losing portfolio.
    record,mark,slot,last,age,prior,gain = z.Ints("record mark slot last age prior gain")
    args = {"read_17":record,"read_13":mark,"arg1":slot,"read_18":last,
            "read_19":age,"arg2":prior,"read_30":gain}
    add = Fragment(lines[525:531]+lines[653:699],args)
    counts = z.And((record/2**32)%256==0,mark!=0,slot<=last+age)
    term = z.If(counts,gain,0)
    prove("CoveredByGains actual resultsThatCount accumulator",words(*args.values()),
          z.And(add.ok,*add.flags,add[149]==least(prior+term,MAX)))
    total,locked,aggregate = z.Ints("total_counted locked total_margin")
    prove("CoveredByGains capped prefix",z.And(total>=0,words(gain)),
          least(least(total,MAX)+gain,MAX)==least(total+gain,MAX))
    env = {"st_capL":cash,"st_lockL":locked,"read_41":stake,"read_39":mm,
           "st_mmL":aggregate,"st_gains":least(total,MAX),"read_38":gain}
    check = Fragment(lines[984:1046],env)
    cover = z.And(total>=0,words(cash,locked,stake,mm,aggregate,gain),
                  aggregate<=cash+locked+total)
    prove("CoveredByGains trigger flag",cover,z.And(*check.flags))
    happened = z.And(cover,check.ok)
    amount = cash+stake+gain
    prove("CoveredByGains profitable takeover still requires a thin loser",happened,z.And(
        check[38]==0,check[30]==amount,check[32]==mm*3/5,amount<mm*3/5,5*amount<3*mm))
    return compare(project,"takeover",2,dict(capital=cash,stake=stake,gain=gain,threshold=mm*3/5),
        dict(available=Z),dict(available=check[30]),happened,"Headline.CoveredByGains takeover")


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,
            "wrong progress project")
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    outputs = {}
    digests = {}
    module,pin = OFFERS[15]
    for tag,(name,expected) in {**call.PINS,15:(module.lower()+".root",pin)}.items():
        key = str(tag)
        row = inventory[key]
        source = (project/name).read_bytes()
        digest = sha256(source).hexdigest()
        frame = history["selectors"][key]
        require(row["generated"] and row["output"]==name and tag in build["generated"] and
                expected==digest==row["source_sha256"]==frame["source_sha256"]==
                build["bindings"][key]["source"] and not frame["closed"] and
                not frame["external_calls"],"unbound progress source "+key)
        outputs[tag] = source.decode("ascii")
        digests[key] = digest

    chain = Builder(project)
    rules = {}
    common = None
    for tag in (10,12):
        guards,tail = walk.parse(outputs[tag],tag,count_closes=(tag==12))
        lines = [""]+[s.strip().replace("look_","") for s in outputs[tag].splitlines()]
        start = 685 if tag==10 else 681
        require(lines[47:627]==lines[start:start+580],"different settlement on replay")
        if tag==10:
            require(all("signer" not in row for row in lines[4:7]) and
                    lines[27]=="for j in 0..len(books)","unsigned refresh layout")
            common = lines[47:655]
            call.booking(chain,lines)
            call.first_visit(chain,lines)
        else:
            require(common==lines[47:655],"different settlement across tags")
            call.close_visit(chain,lines)
        call.gate(chain,tag,guards)
        call.second_visit(chain,tag,lines)
        call.row_effect(chain,tag,lines)
        call.reduction(chain,tag,tail)
        rules[tag] = dict(chain.rules)
    refresh = rules[10]
    fixed_row(refresh)
    survivor = post(refresh,"row")
    prove("CoveredByGains directional refresh survives",
          z.And(refresh["row"][1],refresh["row"][2],v("side")!=0),survivor["cleared"]==0)
    rounds(refresh)
    contracts = [quiet(project,refresh),allocation(project,refresh),
                 settled(project,refresh),first_round(project,refresh),
                 covered(project,rules[12],lines),takeover(project,outputs[15])]
    return dict(targets=["PortfolioText.UpToDateMeansNothingToDo","Headline.EveryGainBecomesCash",
                         "Headline.AllUpToDateOwesNoGain","Headline.CoveredByGains"],
                selectors=[10,12,15],source_sha256=digests,contracts=contracts,scope=__doc__,
                history_proved=False,formal_equivalence=False)
