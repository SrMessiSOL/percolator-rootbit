"""Transfers between the seven Audit.Exit clauses over decoded records.

Derive the holder's money bound from the two ordered passes, including
the lock a thin close actually takes. Carry the same free and locked money
through clears and fixed-ratio claims into asking. The two whole releases
use the stronger original-vault recipient premise. A portfolio with no
positive balance remains in the list and contributes no signed withdrawal.

Use the same Reached projections, typed loader and account frames, ordered
visits, unchanged price and index during release, exact widened arithmetic,
signature and token semantics as current_exit_history. Integer cuts are at
the generated conversion, value, fee and claim quotients. These obligations
link the checked record transitions. They do not construct SVM histories,
certify the compiler, or identify Rootbit execution with Lean.
"""
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_exit_history import ALL, Native, bit, keys
from source_walk import excess


def risk():
    # Earlier holders may have changed the ratio but not this holder's
    # raw units. contractsUp is the ceiling if oi < raw and units otherwise.
    # Bind both rounded products to the *same* mark and rate. A raw-basis
    # value need not fit into a machine word. These real relaxations prove
    # the integer implications by excluding a gap of at least one.
    raw,oi,u,c = z.Reals("raw oi units contracts_up")
    cut = z.And(0<u,u<=raw,0<=oi,oi<=raw,c>=0,
        z.If(oi==raw,c==u,z.And((c-1)*raw<u*oi,u*oi<=c*raw)))
    prove("Exit contracts at the later call use original raw units",cut,
          z.And(c<u+1,z.Implies(oi==0,c<1)),"QF_NRA")
    factor,small,big,scale,a,b = z.Reals("factor smaller larger scale lower upper")
    rounded = z.And(0<=small,small<=big,factor>=0,scale>0,a>=0,b>=0,
        a*scale<=small*factor,small*factor<(a+1)*scale,
        b*scale<=big*factor,big*factor<(b+1)*scale)
    prove("Exit mark and fee floors, including zero contracts",rounded,z.And(
        a<b+1,z.Implies(small==0,a==0)),"QF_NRA")
    lo,hi = z.Ints("floor0 floor1")
    prove("Exit integral floor order",z.And(lo>=0,lo<hi+1),lo<=hi)


def first(native):
    # Select the rounded change of this row, even after the aggregate has
    # changed. The same old entry, market index and prior gain determine
    # lossNow. Clipping at today's aggregate must not affect that loss.
    p,old,due,gain,stake,rise,fall = z.Ints("p old_due current_due gain stake rise fall")
    pre = z.And(keys(p),words(old,due,gain,stake,rise,fall),gain<=old,gain<=due,
                z.Or(rise==0,fall==0))
    b = native("walk_call_book",p,dict(rise=rise,fall=fall),
               dict(gain=gain,owed=due,lock=stake,due=0,used=0))
    booked = gain+least(rise,MAX-old)-fall
    loss = excess(0,booked)
    prove("Exit one original booking funds the same lock and debt",pre,z.And(
        b.admit,b.used+b.due==loss,b.due==excess(loss,stake),
        b.lock+b.used==stake,z.Implies(b.used>0,b.gain==0),
        z.Implies(b.due>0,z.And(b.gain==0,b.lock==0)),
        z.Implies(z.And(old+rise<=MAX,due+rise<=MAX),b.gain==excess(booked,0))))
    # Collector receipts come first. They only add to the market.
    # On a loss the locked payment cannot also be an advance to this
    # same row. On a winding or resolved target there is no advance.
    pool,cross,lent,status,ceiling = z.Ints("pool cross lent status ceiling")
    posted,aggregate = z.Ints("gain_after_book owed_after_book")
    funds = z.And(keys(p),words(pool,cross,lent,status,ceiling,posted,aggregate),
        pool+cross<MAX,status<=2,posted<=aggregate)
    pay = native("walk_call_pay",p,dict(status=status,ceiling=ceiling,ceiling_high=0),
        dict(pool=pool,cross=cross,lent=lent,owed=aggregate,gain=posted,paid=0))
    prove("Exit initial credit cannot consume a winding claim",funds,z.And(
        pay.admit,pay.paid<=pool+cross,pay.gain+pay.paid==posted,
        z.Implies(z.Or(status!=0,posted==0),z.And(pay.paid==0,pay.gain==posted))))
    # Carry the natural sum of debt separately from its saturated word.
    cash,paid,debt,mm = z.Ints("prefix_free paid prefix_due margin")
    resources = z.Int("market_funds_before_lock")
    dom = z.And(pre,words(cash,paid,mm,resources),debt>=0,
          cash+stake+resources<MAX,paid<=resources+b.used,paid<=b.gain)
    a = native("walk_call_look",p,dict(left=b.lock,margin=mm,paid=paid,due=b.due),
               dict(free=cash,debt=least(MAX,debt),kept=0))
    prove("Exit single first pass contribution at the native look",dom,z.And(
        b.admit,cash+stake+paid<MAX,a.admit,a.debt==least(MAX,debt+b.due),a.kept<=mm,
        a.free>=cash,a.free+a.kept+loss==cash+stake+paid+b.due,
        z.Implies(b.due>0,a.kept==0)))


def second(native):
    # The first pass chooses 12 only with negative free equity. Its
    # 'spare' counter counts closures, never a top-up. On 10 the current
    # row is covered by free with at least the unused top-up left over.
    p,tag,free,due,spare,kept,mm,pool,cross,lent,unpaid = z.Ints(
        "p tag free debt spare kept margin pool cross lent unpaid")
    pre = z.And(keys(p),words(free,due,spare,kept,mm,pool,cross,lent,unpaid),kept<=mm,
        free+pool+cross<MAX,z.Implies(due>0,z.And(kept==0,unpaid==0)),
        z.Or(z.And(tag==10,due+spare<=free),z.And(tag==12,spare==0)))
    a = native("walk_call_step",p,dict(due=due,kept=kept,margin=mm),
        dict(free=free,spare=spare,missing=0,lock=0,pool=pool,cross=cross,lent=lent))
    prove("Exit top-up and actual unpaid debt",pre,z.And(a.admit,
        a.spare<=spare,a.spare+a.lock==spare+kept,a.free==excess(free,due),
        a.missing==excess(due,free),z.Implies(a.missing>0,
        z.And(tag==12,a.lock==0,unpaid==0)),z.Implies(tag==12,a.spare==0)))
    # The earlier *active, young* filter in lockAtRisk matters. A market
    # may already have entered wind-down, or it may have been resolved
    # before the schedule. Neither can take a positive lock. The native
    # threshold is bounded by the raw fee from risk() and the emitted
    # smaller-of-two-rates calculation in current_exit_path.
    status,prior,mark,clock,old,last,age,fee,rawfee = z.Ints(
        "status prior mark now start last age threshold raw_fee")
    side,u,index,stake,gain,missing,buffer,im = z.Ints(
        "side units index after_fill residual missing buffer im")
    was_young = z.And(prior==0,mark>0,old<=last+age)
    risk_here = z.If(was_young,rawfee,0)
    eligible = z.And(keys(p),words(status,prior,mark,clock,old,last,age,fee,side,u,index,
         stake,gain,missing,buffer),side<=2,(side==0)==(u==0),z.Implies(side==0,stake==0),
         old<=clock,fee<=rawfee,prior<=2,z.Or(tag==10,tag==12),
         z.Or(status==prior,z.And(prior==0,status==1)),
         z.Implies(missing>0,z.And(tag==12,stake==0,gain==0)))
    t = native("walk_call_trigger",p,dict(missing=missing,unpaid=gain,
            locked=stake,threshold=fee,status=status,mark=mark,side=side,
            age=age,elapsed=excess(clock,last)),dict(attempt=0,thin=0))
    # The fallback with zero loss and empty buffer is not a closure.
    # current_walk_call.close_visit proves this exact selector from the
    # generated close count. Even a complete erasure of a flat slot is
    # possible only when its own lock and unpaid gain were both zero.
    gone = z.And(tag==12,t.attempt==1,z.Or(missing!=0,buffer+stake!=0))
    row = native("walk_call_row",p,dict(gone=bit(gone),side=side,units=u),
                 dict(entry=index,unpaid=gain,mm=mm,im=im,lock=stake,cleared=0))
    lost = stake-row.lock
    prove("Exit omitted lock comes from the original young-market sum",
        z.And(eligible,words(mm,im)),z.And(t.admit,row.admit,row.unpaid==gain,
        lost>=0,lost<=z.If(tag==12,risk_here,0),
        z.Implies(z.Or(status!=0,fee==0),lost==0),
        z.Implies(lost>0,z.And(gone,was_young,stake<fee))))


def holder(native):
    # Induct over the common ordered list. The first equality is the
    # first-pass ledger. The second accounts for the spare decrements,
    # actual stores and the discarded lock of each second-pass visit.
    # Sums of debt, losses and exposures are naturals, never machine sums.
    cap,gross,locked,kept,due,loss,paid = z.Ints(
        "capital gross locked kept due loss paid")
    initial,spare,written,dropped,exposure,tag = z.Ints(
        "start_spare spare written dropped exposure tag")

    def inv(g,l,k,d,x,a,s,w,b,r):
        return z.And(*(v>=0 for v in (l,k,d,x,a,s,w,b,r)),
             cap<=g,s<=initial,g+k+x==cap+l+a+d,initial+k==s+w+b,
             b<=z.If(tag==12,r,0))

    start = z.And(words(cap,initial),z.Or(tag==10,tag==12))
    prove("Exit empty holder has no loss",start,inv(cap,0,0,0,0,0,initial,0,0,0))
    step = inv(gross,locked,kept,due,loss,paid,spare,written,dropped,exposure)
    credit,stake,k,debt,x,p,left,retained,burn,risk = z.Ints(
        "credit stake head_kept head_due head_loss head_paid left retained burn risk")
    # The previous two lemmas give these equalities from the same native
    # row. No equality between the discovery order and physical order is
    # needed because write_columns is a one-to-one permutation.
    cell = z.And(*(a>=0 for a in (credit,stake,k,debt,x,p,left,retained,burn,risk)),
         credit+k+x==stake+p+debt,left<=spare,left+retained+burn==spare+k,
         burn<=z.If(tag==12,risk,0))
    prove("Exit lock ledger over the next physical replacement",z.And(step,cell),
          inv(gross+credit,locked+stake,kept+k,due+debt,loss+x,paid+p,
              left,written+retained,dropped+burn,exposure+risk))

    # At exhaustion, apply the verified physical column reduction
    # to exactly the final locks and the gate selected by natural debt.
    p,flag,counter = z.Ints("holder old_flag closed")
    mm,im,l = (z.IntVector(name,8) for name in ("maint","init","retained"))
    columns = {name+str(i):v for name,col in (("m",mm),("i",im),("l",l))
               for i,v in enumerate(col)}
    end = z.And(step,keys(p),words(cap,gross,locked,initial,flag,counter,*columns.values()),
        gross<MAX,tag==z.If(due>gross,12,10),initial==excess(gross,due),
        written==z.Sum(l),z.Sum(mm)<=MAX,z.Sum(im)<=MAX,written<=MAX)
    out = native("walk_call_totals",p,
          dict(tag=tag,spare=z.If(tag==12,counter,spare),**columns),
          dict(capital=cap,locked=locked,mm=0,im=0,bankrupt=flag))
    now = out.capital+out.locked
    at_risk = z.If(due<=cap,0,exposure)
    prove("Exit lossNow and lockAtRisk through the final header",end,z.And(
        out.admit,now==spare+written,
        cap+locked<=now+loss+at_risk,
        z.Implies(dropped==0,cap+locked<=now+loss),
        z.Implies(tag==12,due>cap)))
    # MarketOpensAgain stops early on bankruptcy. Every holder outside
    # the consumed prefix has its original portfolio in that case.
    nxt = z.Int("untouched_holder")
    balances = z.Array("holder_money",z.IntSort(),z.IntSort())
    saved = z.Store(balances,p,now)
    prove("Exit monetary bound on the unvisited stopping suffix",z.And(
        keys(p,nxt),p!=nxt,words(cap,locked),loss>=0,at_risk>=0,
        balances[nxt]==cap+locked),z.And(saved[nxt]==balances[nxt],
        cap+locked<=saved[nxt]+loss+at_risk),"QF_AUFLIA")


def released(native):
    # Compose 13 and 17 at the original index, including an already
    # resolved market (no clearance and an unchanged quotient). Partial
    # exit retains other portfolio locks. On the two whole exits the
    # last row leaves the holder's entire money in free capital.
    p,j,units,stake,cash,locks,gain = z.Ints("holder j units stake free locked gain")
    pool,total,n,d,q = z.Ints("pool total numerator denominator payment")
    old,loss,risk,prior = z.Ints("old_money loss risk previous_shares")
    floor = excess(old,loss+risk)
    money = cash+locks
    pre = z.And(keys(p),words(j,units,stake,cash,locks,gain,old),j<8,
        stake<=locks,z.Implies(units==0,stake==0),money<=MAX)
    row = native("exit_history_row",p,dict(slot=j),
        dict(cash=cash,locked=locks,stake=stake,units=units,gain=gain,clear=0,wire=0))
    prove("Exit own completion keeps the same gain and money",pre,z.And(
        row.admit,row.units==0,row.stake==0,row.locked==locks-stake,
        row.cash+row.locked==money,row.gain==gain,
        row.wire==z.If(gain==0,0,17+256*j)))
    # The lower bound is conditional on NoGainCut. Releasing a market
    # and collecting its *actual* outstanding amount never needs it.
    budget = z.And(pre,words(pool,total,n,d,q),n<=d,gain<=total,
        money+pool<MAX,q<=gain,q<=pool,z.Implies(d==0,q==0))
    collect = native("exit_collect",p,dict(share=q),
        dict(capital=row.cash,gain=row.gain,owed=total,pool=pool,numerator=n,denominator=d))
    claim = row.wire!=0
    after = z.If(claim,collect.capital,row.cash)
    remain = z.If(claim,collect.gain,row.gain)
    prove("Exit release even on haircut, flat claim or zero denominator",budget,z.And(
        row.admit,z.Implies(claim,z.And(collect.admit,collect.numerator==n,
            collect.denominator==d,collect.owed==total-gain)),
        remain==0,after+row.locked==money+q,
        z.Implies(locks==stake,z.And(after==money+q,row.locked==0))))
    # Under NoGainCut, earlier booking and exact counts identify this
    # gain and the final quotient. For a DEX this fold adds one floor
    # per market; for a single dead market only the selected one.
    base = z.And(words(old,money),loss>=0,risk>=0,old<=money+loss+risk)
    prove("Exit start PaidOut after one real walk",base,floor<=money)
    prefix = z.And(budget,loss>=0,risk>=0,prior>=0,floor+prior<=money)
    result = native("exit_history_claim",p,dict(share=q),
        dict(cash=row.cash,locked=row.locked,floor_money=floor,previous=prior,money=0))
    prove("Exit exact paid floor with original and already resolved markets",prefix,z.And(
        row.admit,result.admit,result.cash==after,result.locked==row.locked,
        result.money==after+row.locked,result.previous==prior+q,
        floor+result.previous<=result.money,
        old+prior+q<=result.money+loss+risk))


def withdraw(native):
    # This is the actual free money after release. Distinct portfolios
    # may still share a recipient. Original recipient capacity plus the
    # initial vault bounds every later credit to this recipient.
    p,old,first,paid,elsewhere,vault,cash,tail,same,flag = z.Ints(
        "holder receipt initial_vault credited to_other vault cash tail same_due flag")
    received = old+paid
    budget = z.And(keys(p),words(old,first,vault,cash,flag),paid>=0,elsewhere>=0,
        paid+elsewhere+vault==first,0<=same,same<=tail,cash+tail<=vault,
        old+first<=MAX)
    step = native("exit_history_leave",p,dict(same=1),
        dict(cash=cash,flag=flag,vault=vault,watched=received,calls=0))
    prove("Exit asking after the last release includes all shared payments",budget,z.And(
        step.admit,step.calls==bit(cash>0),step.cash==0,step.vault>=tail,
        step.flag==z.If(cash==0,flag,0),step.watched==old+paid+cash,
        step.vault+paid+cash+elsewhere==first,step.watched+same<=MAX))
    # AlwaysCanClose has the weaker single-amount capacity premise and
    # uses an unconditional 7 even for zero. The same two instructions
    # must work after any intervening deposit that still fits.
    owner,rent,refund = z.Ints("owner rent refund")
    closing = z.And(keys(p,owner),p!=owner,words(rent,refund,cash,vault,old,flag),
        rent>0,refund+rent<=MAX,cash<=vault,old+cash<=MAX)
    single = native("exit_history_leave",p,dict(same=1),
        dict(cash=cash,flag=flag,vault=vault,watched=old,calls=0))
    pair = native("exit_history_close",p,dict(word=ALL),
        dict(cash=cash,tokens=old,vault=vault,rent=rent,owner_sol=refund),
        ("signer_key",owner))
    prove("Exit empty portfolio and ALL close share the same debit",closing,z.And(
        single.admit,pair.admit,single.vault==pair.vault,single.watched==pair.tokens,
        pair.cash==single.cash,pair.rent==0,pair.owner_sol==refund+rent,
        z.Implies(single.calls==0,z.And(pair.tokens==old,pair.vault==vault))))


def verify(project,history):
    native = Native(project,history)
    links = json.loads((project/"current-exit_history.json").read_bytes())
    require(links["source_sha256"]==native.hashes,"changed Exit handler")
    for spec in links["contracts"]:
        require(spec["verification"]["status"]=="proved" and
                spec["verification"]["accepting_paths"],"missing Exit proof")
        native.checked[spec["file"]] = "exit_history",spec["sha256"]
    risk()
    first(native)
    second(native)
    holder(native)
    released(native)
    withdraw(native)
    require({s["file"] for s in links["contracts"]}<=native.used.keys(),
            "unused Exit constructor")
    return dict(contracts=links["contracts"],source_sha256=native.hashes,
        targets=links["targets"],scope=__doc__,uses=native.used,
        formal_equivalence=False,history_proved=False)
