"""Constructive steps for Audit.Exit on the loaded records.

Use Reached consequences Sane, CountsAreExact and VaultCovers, the
respective audit's holder, scheduling and token hypotheses, the compiled
layouts' typed account/clock/lookup model and SPL transfer frames. Use the
local walk totality proof, exact widened quotients and ordered permutation
from current_walk_total, current_release and current_exit_route. These are
inductive source obligations. The substitution into the complete list
inductions, history invariants, and construction of raw EntryStep, Unsigned
and Leave witnesses in Lean remain outside this model.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_exit import sums_exact, zero_balances
from current_records import M, MKTP, PFLO
from current_release import clear_state, claim_state
from current_trading import observe
from current_walk import writes
from current_walk_call import bit, PINS
from current_walk_witness import CAP, OI
from current_withdraw import instantiate
from rootbit_observations import observations
from source_claim import P, M as R
from source_lookup import parse as withdrawal
from source_walk import decision, excess, parse
from source_walk_close import Fragment, threshold

Z = z.IntVal(0)
TARGETS = ["Exit."+s for s in ("OwnExitEver","NobodyStuckEver","MarketOpensAgain",
           "EverybodyCanLeave","EverybodyLeavesADeadMarket","EverybodyLeavesTheDex")]


def choose(sources):
    # Each debt and credit is the output of the same book and look that
    # drives current_walk_total. Here derive its antecedent for either
    # walk, rather than taking a branch or a successful walk as input.
    capital, vault = z.Ints("capital vault")
    due, credit = z.IntVector("charge",8), z.IntVector("credit",8)
    older = [sum(due[:i],Z) for i in range(9)]
    gross = capital+z.Sum(credit)
    total = older[-1]
    broken = [d > excess(gross, older[i]) for i,d in enumerate(due)]
    dom = z.And(words(capital,vault,*due,*credit),gross<=vault,vault<MAX)
    gates = {}
    for tag in (10,12):
        guards,_ = parse(sources[tag],tag,count_closes=tag==12)
        inp,ok,_,cash,debt = decision(tag,guards,count_closes=tag==12)
        gates[tag] = z.substitute(z.And(inp,ok),(cash,gross),(debt,total))
    take = total>gross
    prove("Exit choose from all eight Broke positions",dom,z.And(
        take==z.Or(*broken), z.If(take,gates[12],gates[10]),
        z.Implies(total<=capital,z.Not(take)),
        z.Implies(take,z.And(total>capital,least(total,MAX)>gross))))
    # The target is winding (or an active zero-OI market with a young
    # price). Another active market was young at the proposed slot. It
    # may now wind down, but cannot have acquired a new price. A resolved
    # market has only flat positions and never has a debt.
    state, prior, old, now, mark, last, age, amount, units = z.Ints(
        "status initial_status old_slot walk_slot mark last age debt units")
    young = z.And(mark>0,now<=last+age)
    route = z.And(words(prior,state,old,now,mark,last,age,amount,units), old<=now,
        z.Or(state==prior,z.And(state==1,prior==0)),state<=2,
        z.Implies(state==0,young), z.Implies(state==2,units==0),
        z.Implies(units==0,amount==0))
    prove("Exit supplies Broke oracle and original thin eligibility",route,z.And(
        z.Implies(amount>0,z.Or(state==1,z.And(state==0,young))),
        z.Implies(state==0,z.And(prior==0,mark>0,old<=last+age))))


def book(project, both):
    # Gain truncation never increases lossNow. In particular, after
    # other holders' calls have changed owed, the loss and debt are
    # still computed from the holder's original lock and gain.
    old, owed, prior, rise, fall, lock, free, mm, pool, cross, lent = z.Ints(
        "gain owed original_owed rise fall lock free mm pool cross lent")
    pre = z.And(words(old,owed,prior,rise,fall,lock,free,mm,pool,cross,lent),
         old<=prior,old<=owed,z.Or(rise==0,fall==0),mm<=CAP,
         pool+cross+free<MAX)
    loss = excess(Z,old+least(rise,MAX-prior)-fall)
    due = excess(loss,lock)
    lines = both[12]
    require(lines[47:655]==both[10][47:655],"Exit same first walk")
    b = Fragment(lines[216:282]+lines[308:332],{49:rise,65:fall,4:old,34:owed,5:lock})
    kept = Fragment(lines[1100:1110],{85:b[85],109:mm})
    prove("Exit exact loss despite intervening changes to totalPosPnl",pre,z.And(
        b.ok,*b.flags,kept.ok,b[88]==due,b[76]+due==loss,b[85]+b[76]==lock,
        kept[128]==least(b[85],mm),z.Implies(due>0,z.And(b[85]==0,b[86]==0)),
        z.Implies(owed+rise<=MAX,b[86]==excess(old+rise,fall))))
    for tag in (10,12):
        # The refresh can use its own remaining top-up. Only operation
        # 12 can leave missing debt, and it has no top-up at all.
        delta = 4 if tag==10 else 0
        spare = z.Int("top_up") if tag==10 else Z
        relevant = z.And(pre,words(spare),spare+due<=free if tag==10 else True)
        p = Fragment(both[tag][1281+delta:1367+delta],{88:b[88],128:kept[128],
             109:mm,154:cross,157:pool,158:lent,"free":free,"spare":spare})
        prove("Exit charged in visit order "+str(tag),relevant,z.And(
            p.ok,p[174]==excess(free,due),p[175]==excess(due,free),
            p[182]+p[181]==kept[128]+spare,p[182]<=mm,
            z.Implies(p[175]>0,z.And(p[182]==0,b[86]==0)),
            p[172]+p[170]==pool+cross+free-p[174],
            z.Implies(due<=free,p[175]==0)))
    # locked here counts the residual after loss, including the excess
    # that the settlement releases to capital before paying free debt.
    return observe(project,"exit_path_book",4,dict(loss=loss),
             dict(locked=lock,free=free),
             dict(locked=b[85],free=p[174],due=b[88],missing=p[175]),pre,
             "Exit.lossNow selects the same missing amount")


def economic():
    # Summing the booked visits, including the top-ups. Use mathematical
    # naturals throughout: sums of losses need not fit in one word.
    cash, locked, used, due, release, payout, added, thin, risk = z.Ints(
        "start locks from_lock debt released payable filled forfeited exposed")
    gross = cash + release + payout
    payment = least(gross,due)
    spare = gross-payment
    chooses12 = due>gross
    final = spare-added + locked-used-release+added-thin
    dom = z.And(words(cash,locked),*(x>=0 for x in (used,due,release,payout,added,thin,risk)),
            used+release<=locked,added<=spare,thin<=risk,z.Implies(z.Not(chooses12),thin==0))
    prove("Exit loss and original risk only when needed",dom,z.And(
        cash+locked<=final+used+due+z.If(due<=cash,0,risk),
        z.Implies(thin==0,cash+locked<=final+used+due),
        z.Implies(chooses12,z.And(added==0,spare==0))))
    # The price and rates have not moved. A previous holder may have
    # changed the conversion ratio. The upper contract count still
    # cannot exceed this row's unchanged raw units.
    raw,oi,u,c = z.Reals("basis oi units contracts_up")
    prove("Exit raw upper bound on thin price",z.And(
        0<u,u<=raw,0<=oi,oi<raw,(c-1)*raw<u*oi),
        c<u+1,"QF_NRA")
    x,y,r = z.Reals("smaller larger multiplier")
    prove("Exit raw value and raw fee products",z.And(0<=x,x<=y,r>=0),
          x*r<=y*r,"QF_NRA")
    a,b = z.Ints("actual raw")
    prove("Exit both fee floors",z.And(0<=a,a<=b),
          z.And(a/1000000<=b/1000000,a/10000<=b/10000))


def close(project,lines):
    # Specialize the *emitted* close branch to the actual trigger, then
    # inspect the row, side counters and wind-down fields it stores.
    threshold(lines)
    side,units,idx,now,last,age,mark,since,state = z.Ints(
        "side units idx now last age mark since status")
    missing,gain,lock,fee,buffer,pool,cross,lent,free,mm,im = z.Ints(
        "missing unpaid lock fee buffer pool cross lent free mm im")
    had,own,opposite,other,legs,converted,n = z.Ints(
        "had own opposite other legs converted n")
    young = z.And(mark>0,now<=last+age)
    dom = z.And(words(side,units,idx,now,last,age,mark,since,state,missing,gain,lock,
               fee,buffer,pool,cross,lent,free,mm,im,had,own,opposite,other,legs,converted,n),
          n<8,side<=2,state<=2,had<=OI,units<=own,converted<=had,
          (side==0)==(units==0),z.Implies(side!=0,z.And(legs>0,state!=2)),
          z.Implies(side==0,z.And(lock==0,missing==0)),
          z.Implies(state==0,z.And(young,had==opposite)),
          z.Implies(missing>0,z.And(lock==0,gain==0,free==0)),
          pool+cross+lock+buffer<MAX)
    start,bindings = writes(lines)
    a = Fragment(lines[1398:1609]+lines[1623:start],
        {1:side,2:units,7:state,11:last,12:age,13:since,18:mark,23:bit(state==0),
         25:idx,28:had,31:own,37:opposite,39:other,40:buffer,41:legs,109:mm,126:im,
         159:gain,170:cross,172:pool,173:lent,174:free,175:missing,182:lock,193:fee,
         248:converted,"walk_slot":now,"spare":n})
    require(len(a.stale)==1,"Exit oracle checks")
    out = {k:a[i] for k,i in bindings.items() if k not in ("counter","gains")}
    broke = missing>0
    forfeits = z.And(side!=0,state==0,gain==0,missing==0,
                     z.Or(lock==0,lock<fee),buffer+lock!=0)
    removed = z.Or(broke,forfeits)
    survive = z.And(side!=0,z.Not(removed))
    prove("Exit total closure, survivor and exact debt draw",dom,z.And(
        *a.flags,a.ok,*a.stale,
        a.env["next_c"]==n+bit(removed),
        out["buffer"]==buffer-least(buffer,missing)+z.If(forfeits,lock,0),
        out["pool"]>=pool,out["legs"]==legs-bit(removed),
        out["raw"]==own-z.If(removed,units,0),
        z.Implies(removed,z.And(out["clear"]==1,gain==0,lock<=fee)),
        z.Implies(survive,z.And(out["clear"]==0,out["index"]==idx,
           out["lock"]==lock,out["unpaid"]==gain,out["status"]==state)),
        z.Implies(state==1,z.And(out["status"]==1,out["wind_down_slot"]==since,
           out["unpaid"]==gain,z.Implies(removed,lock==0))),
        z.Implies(state==2,z.And(out["status"]==2,out["unpaid"]==gain))))
    # If NoContracts then contractsUp=0, and both floors in threshold
    # are zero. If the buffer empties, stop immediately. Later holders'
    # portfolios have not changed. Otherwise use 13 only for a survivor.
    empty = z.And(dom,state==0,had==0,fee==0,side!=0)
    wind = z.And(missing>0,buffer<=missing)
    prove("Exit NoContracts at this holder and the next",empty,z.And(
          out["own"]==0,out["other"]==0,out["status"]==bit(wind),
          out["buffer"]==excess(buffer,missing),
          z.Implies(wind,z.And(out["buffer"]==0,out["clear"]==1)),
          z.Implies(z.Not(wind),out["raw"]-z.If(survive,units,0)==own-units)))
    return observe(project,"exit_path_empty",3,dict(missing=missing),
              dict(state=state,buffer=buffer,own=had,other=opposite),
              {name:out[source] for name,source in (("state","status"),("buffer","buffer"),
                                                     ("own","own"),("other","other"))},
              empty,"Exit.MarketOpensAgain zero OI or exhausted buffer")


def clear_and_claim(project,sources):
    p,c,loaded,effect = clear_state(sources[13])
    row = p.row
    m = lambda at:p.before[M,at,8]
    after = lambda at:p.after[M,at,8]
    gain = p.original[64]
    # If 12 removed the unit, the counter was already consumed. Apply
    # 13 only on the complementary nonflat branch (including 10).
    remaining,opposite = z.Ints("remaining_units remaining_opposite")
    long = p.side==1
    own = z.If(long,after(336),after(344))
    other = z.If(long,after(344),after(336))
    tail = z.And(remaining>=0,opposite>=0,c["raw"]==remaining+p.original[48],
                 z.If(long,m(344),m(336))==opposite)
    key = sum(row[k]*2**(8*(k-16)) for k in (16,24,32,40))
    keep = z.And(effect,own==remaining,other==opposite,
                 after(352)==m(352)-1,(row[0]%256!=0)==(gain>0),row[0]/256%256==0,
                 row[48]==0,row[64]==gain,row[88]==0,
                 z.Implies(gain>0,z.And(key==p.meta[M]["key"],row[8]==m(8))))
    prove("Exit same physical survivor drops units once",z.And(loaded,tail),keep,
          timeout_ms=60_000)
    prove("Exit active zero-contract survivor remains open for business",
          z.And(loaded,tail,c["status"]==0),z.And(
          keep,after(320)==0,after(328)==0,p.after[M,4,1]==0))

    # Pass the *actual* output header, gain, keys and physical index
    # into the other generated program. Resolution and other claims
    # can change the market balances and the portfolio capital. They
    # cannot move this row. Do not identify these balances across calls.
    q,read,needed,paid,share = claim_state(sources[17])
    cap = z.Int("capital_before_claim")
    lookup = [(q.ix[0,1],z.IntVal(17)),(q.ix[1,1],p.i),(q.length,p.length),
              (q.meta[R]["key"],p.meta[M]["key"]),
              (q.meta[R]["lamports"],p.meta[M]["lamports"]),
              (q.before[P,104,8],cap),(q.before[R,16,32],p.before[M,16,32]),
              (q.leg[0,1],row[0]%256),(q.leg[1,1],row[0]/256%256),
              (q.leg[8,8],row[8]),(q.leg[16,32],key)]
    lookup.extend((q.leg[i,8],row[i]) for i in (48,56,64,72,80,88))
    def bind(expr):
        return z.substitute(expr,*lookup)
    market = lambda at:q.before[R,at,8]
    wide, floor = z.Ints("share_product share_floor")
    # Covered implies the share bounds (claim_state). These are the
    # projections of the exact ratio, even when its denominator is zero.
    dom = z.And(loaded,tail,c["status"]==1,gain>0,
          bind(z.And(*q.domain)),q.before[R,0,4]==MKTP,q.before[R,4,1]==2,
          gain<=market(376),market(408)<=market(416),
          cap+sum(market(k) for k in (360,368,392,400))<MAX,
          0<=wide,wide<=MAX**2,0<=floor,floor<=MAX**2,share<=gain,share<=market(360))
    paid_cap = bind(read(q.after[P,104,8]))
    left = bind(read(q.after[R,376,8]))
    cleared = bind(read(dict(q.clear)[64]))
    prove("Exit 17 consumes the same survivor after 13 and 16",dom,z.And(
        bind(needed),bind(paid),paid_cap==cap+share,cleared==0,
        left==market(376)-gain,bind(q.ix[1,1])==p.i,
        *(bind(read(q.after[R,i,8]))==market(i) for i in (408,416))))
    return observe(project,"exit_path_claim",3,dict(slot=p.i,share=share),
        dict(capital=cap,gain=row[64],total=market(376)),
        dict(capital=paid_cap,gain=cleared,total=left),dom,
        "Exit clear to fixed-ratio claim in the same slot")


def schedule(sources):
    # Construct both slot choices for one arbitrary member of AllOver.
    # A wind-down marker is never in the future on a reached chain.
    # A resolution never runs on the already-resolved branch.
    from current_records import typed
    from current_resolve import Resolve
    from source_market import CheckedSource
    w = CheckedSource(sources[14])
    s = w.before[M,4,1]
    old = w.before[M,456,8]
    later = z.Int("later_slot")
    start = z.And(typed(w,14,[(M,("mut","owned"),472)]),w.meta[M]["lamports"]>0,
        w.before[M,0,4]==MKTP,s<=2,words(later),w.clock<=later,
        z.Implies(s==0,w.before[M,288,8]+w.before[M,264,8]<w.clock),
        z.Implies(s==1,old<=w.clock),
        z.Or(w.clock<later,s==2,z.And(s==1,old<w.clock)))
    since = z.If(s==0,w.after[M,456,8],old)
    prove("Exit choose first slot and retain original wind marker",start,z.And(
        z.Implies(s==0,z.And(w.ok,w.after[M,4,1]==1)),
        z.Implies(s!=2,since<later)))
    # Keep one market through all holder visits. 12 preserves this
    # marker on a winding market and 13 writes neither status nor clock.
    # ExactCounts on the empty suffix gives both raw totals below.
    r = Resolve(sources[16])
    v = lambda i:r.before[M,i,8]
    dest = lambda i:r.after[M,i,8]
    finish = z.And(*r.domain,r.count==1,r.ix_len==1,r.length==472,
        r.ix[0,1]==16,r.writable,r.owned,r.meta[M]["lamports"]>0,r.before[M,0,4]==MKTP,
        r.before[M,4,1]==1,v(352)==0,v(336)==0,v(344)==0,v(320)<=v(336),v(328)<=v(344),
        v(360)+v(368)+v(392)+v(400)<MAX)
    # Different transactions use different snapshots, even though the
    # standalone interpreters use the same names for clock and fields.
    terms = [(r.clock,later),(v(456),since),(r.ix[0,1],z.IntVal(16)),
             (r.before[M,4,1],z.IntVal(1))]
    # Apart from the marker, no market balance at resolution is
    # identified with its pre-wind value. In particular OI can change.
    terms.extend((value,z.FreshInt("at_resolution")) for loc,value in r.before.items()
                 if loc not in ((M,4,1),(M,456,8)))
    def at(expr):
        return z.substitute(expr,*terms)
    prove("Exit resolve at the scheduled slot",z.And(start,s!=2,at(finish)),at(z.And(
          r.ok,dest(416)==v(376),dest(408)==least(v(376),v(360)),r.after[M,4,1]==2)))
    count,first,second = z.Ints("markets first second")
    prove("Exit one market extends the two scheduled passes",z.And(
          start,count>=0,first>=0,second>=0,first<=count,second<=count),z.And(
          first+bit(s==0)<=count+1,second+bit(s!=2)<=count+1))


def holder_budget():
    # For one holder, enumerate the actions from the actual fields
    # after a single sorted walk, independent of physical row order.
    # A deleted or absent row contributes zero. A surviving sided row
    # with a gain needs *both* a clear and a claim. Flat rows bypass 13.
    units, gain = z.IntVector("post_units",8), z.IntVector("post_gain",8)
    target = z.Int("target_slot")
    prior, first, visited = z.Ints("prior first visited")
    dom = z.And(words(*units,*gain),-1<=target,target<8,
                visited>=0,prior>=0,first>=0,first<=1)
    clears,claims = ([bit(x>0) for x in col] for col in (units,gain))
    one = lambda actions:z.Sum([z.If(target==i,x,Z) for i,x in enumerate(actions)])
    clear, claim = one(clears), one(claims)
    prove("Exit same holder in clear and claim schedules",dom,z.And(
        first+1+clear<=3, 1+clear<=2,1+clear+claim<=3,
        z.Implies(prior<=3*visited,first+prior+1+clear+claim+1<=2+3*(visited+1)),
        z.Implies(prior<=18*visited,prior+1+z.Sum(clears)+z.Sum(claims)<=18*(visited+1)),
        z.Implies(prior<=2*visited,prior+1+clear<=2*(visited+1))))
    # No-contract market. Stop on first wind-down. Otherwise consume a
    # full suffix of UnitHolders. The opposite side is unchanged.
    left,other,next_units,rest = z.Ints("left other head rest")
    long = z.Bool("long")
    l,r = z.If(long,left,other),z.If(long,other,left)
    next_l,next_r = l-z.If(long,next_units,0),r-z.If(long,0,next_units)
    prove("Exit shrink raw sums until Reopened or stop",z.And(
        words(left,other,next_units),next_units<=left,rest==left+other-next_units),z.And(next_l>=0,next_r>=0,next_l+next_r==rest,
            z.Implies(rest==0,z.And(next_l==0,next_r==0))))


def leave(project, source):
    # d.word is a wire field. d.amount in Leave.step is the *resolved*
    # amount. Instantiate an actual ALL request, at the owner's turn.
    w,leg = withdrawal(source,current=True,withdraw_all=True)
    domains,oks,_,active,_,_ = zip(*(instantiate(w,leg,i) for i in range(8)))
    capital,locked = (P,104,8),(P,112,8)
    cap = w.before[capital]
    original,paid,owed,tail,vault,first,other,slot = z.Ints(
        "initial_recipient sent same_suffix tail current_vault initial_vault elsewhere later")
    # Fix the current destination. 'paid' and 'owed' are the sums for
    # this key in the earlier and later sublists, both taken at the
    # post-claim snapshot. The portfolio keys, unlike recipients, are
    # distinct. No condition is put on the owner of the destination.
    received = original+paid
    budget = z.And(words(original,vault,first,slot),paid>=0,other>=0,owed>=0,
                   owed<=tail,paid+other+vault==first,cap+tail<=vault,
                   original+paid+cap+owed<=MAX)
    dom = z.And(*w.domain,*domains,sums_exact(w),z.Not(z.Or(*active)),
        *(w.meta[r]["lamports"]>0 for r in ("dex",P,"destination","vault")),
        w.before["dex",0,4]==int.from_bytes(b"PDEX","little"),w.before[P,0,4]==PFLO,
        w.before[P,8,32]==w.meta["dex"]["key"],w.before[P,40,32]==w.meta["owner"]["key"],
        w.before["dex",8,32]==w.meta["mint"]["key"],
        w.before["dex",40,32]==w.meta["vault"]["key"],budget,cap>0)
    args = [(w.signed,z.BoolVal(True)),(w.ix[0,1],z.IntVal(7)),
            (w.ix[1,8],z.IntVal(MAX)),(w.clock,slot)]
    at = lambda expr:z.substitute(expr,*args)
    qty = at(w.qty)
    # Apply the substitution both to the typed domain and to *all*
    # emitted guards, stores, event and PaysOut (including CPI amount).
    start = at(dom)
    prove("Exit construct one Leave.step",start,z.And(
        at(z.And(w.ok,*oks,*w.effects.values(),w.amount==cap,w.signed,zero_balances(w))),
        at(w.clock)==slot,at(w.after[capital])==0,at(w.after[locked])==0,qty==cap,
        vault-qty>=tail,paid+qty+other+vault-qty==first,
        received+qty+owed==original+paid+cap+owed,received+qty+owed<=MAX))
    # After a dead-market release the stronger room premise is on the
    # *old vault*. The unsigned phase never moves tokens.
    prove("Exit room from pre-release vault",z.And(words(original,first,vault,cap),
          paid>=0,other>=0,paid+other+vault==first,cap+tail<=vault,
          0<=owed,owed<=tail,original+first<=MAX),
          original+paid+cap+owed<=MAX)
    return observations(project,"exit_path_leave",5,{
        "balances.key":w.meta[P]["key"],"owner_key.key":w.meta["owner"]["key"],
        "word":at(w.ix[1,8]),"sent":qty,"still_owed":owed,
        "balances.capital":cap,"balances.tokens":received,"balances.vault":vault},
        {"balances.capital":at(w.after[capital]),"balances.tokens":received+qty,
         "balances.vault":vault-qty},"owner_key",start,
        "Exit.Leave.step resolved amount at requesting portfolio")


def verify(project,history):
    sources,refs = {},{}
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    for tag in (7,10,12,13,14,16,17):
        key = str(tag)
        entry = rows[key]
        raw = (project/entry["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        item = history["selectors"][key]
        require(entry["generated"] and digest==entry["source_sha256"]==item["source_sha256"],
                "Exit path binding "+key)
        sources[tag],refs[key] = raw.decode("ascii"),digest
        if tag!=7:
            require("signer" not in sources[tag] and not item["external_calls"],
                    "Exit unsigned phase "+key)
        if tag in PINS:
            require(digest==PINS[tag][1],"Exit totality source "+key)
    both = {tag:[""]+[s.strip().replace("look_","") for s in sources[tag].splitlines()]
            for tag in (10,12)}
    choose(sources)
    economic()
    schedule(sources)
    holder_budget()
    reports = [book(project,both),close(project,both[12]),
               clear_and_claim(project,sources),leave(project,sources[7])]
    return dict(contracts=reports,targets=TARGETS,source_sha256=refs,scope=__doc__,
                history_proved=False,formal_equivalence=False)
