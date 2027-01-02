"""Exit on dead markets and active markets with no contracts.

Use the typed, non-aliasing Core loader, clock, lookup and arithmetic
models, including the Euclidean quotient cuts of 13 and 17 and the
matched row. Assume the local consequences of Sane, CountsAreExact and
vault coverage at each call. Use the walk settlement, current index,
thin-lock and stable account premises of the portfolio reports.
The call bounds use the holder lists and their distinct market rows.
These are conditional progress, accounting and call-count lemmas. They
do not construct the upstream Reached or Unsigned chain witnesses.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_records import M, MKTP, PFLO, typed
from current_resolve import Resolve
from rootbit_observations import observations
from source_claim import Claim, M as R, P, linear, promises
from source_market import CheckedSource
from source_search import Indexed, contract
from source_walk import decision, parse


def wind(source):
    p = CheckedSource(source)
    loaded = typed(p,14,[(M,("mut","owned"),472)])
    later = z.Int("later")
    dead = z.And(loaded,p.meta[M]["lamports"]>0,p.before[M,0,4]==MKTP,
                 p.before[M,4,1]==0,p.before[M,288,8]+p.before[M,264,8]<p.clock,
                 words(later),later>p.clock)
    prove("Exit starts wind-down now",dead,z.And(p.ok,p.after[M,4,1]==1,
          p.after[M,456,8]==p.clock,p.after[M,456,8]<later))
    now,since = z.Ints("now since")
    prove("Exit reuses a previous wind-down",z.And(words(now,later,since),since<=now,now<=later,
          z.Or(now<later,since<now)),since<later)


def clear_state(source):
    p = Indexed(source)
    c = contract(p)
    # Supply a surviving directional row after refresh. The no-contract
    # branch has zero interest, so the quotient bound forces zero held.
    f = p.before
    m = lambda i: f[M,i,8]
    h = lambda i: f[P,i,8]
    row = p.original
    key = sum(row[i]*2**(8*(i-16)) for i in (16,24,32,40))
    dom = z.And(c["domain"],p.ix[0,1]==13,p.length==904,p.meta[M]["lamports"]>0,
                p.meta[P]["lamports"]>0,f[M,0,4]==MKTP,f[P,0,4]==PFLO,
                key==p.meta[M]["key"],f[M,16,32]==f[P,8,32],
                z.Or(c["status"]==1,z.And(c["status"]==0,m(320)==0,m(328)==0)),
                z.Or(p.side==1,p.side==2),row[56]==c["index"],
                row[48]>0,row[48]<=c["raw"],c["oi"]<=c["raw"],m(352)>0,
                h(104)+h(112)<=MAX,h(112)>=row[88],h(120)>=row[72],h(128)>=row[80])
    step = z.And(p.ok,c["money"],c["market"],c["legs"],c["preserved"],
                 p.row[0]/256%256==0,p.row[88]==0,p.row[64]==row[64])
    return p,c,dom,step


def clear(project,source):
    p,c,dom,step = clear_state(source)
    f,row = p.before,p.original
    for status in (0,1):
        prove("Exit clears a settled leg at status "+str(status),z.And(dom,c["status"]==status),
              step,timeout_ms=60_000)
    def fields(state,leg):
        return {"balances.capital":state[P,104,8],"balances.total":state[P,112,8],
                "balances.locked":leg[88],"balances.units":leg[48],"balances.gain":leg[64],
                "balances.legs":state[M,352,8]}
    return observations(project,"exit_clear",5,
        {"balances.key":p.meta[P]["key"],"status":c["status"],"interest":c["oi"],**fields(f,row)},
        fields(p.after,p.row),None,dom,"Exit own money and pending gain")


def resolve(project,source):
    p = Resolve(source)
    # Resolve has one role and never reads its public key. Quantify it
    # separately, as in current_resolve.
    key = p.symbol("market_key",32)
    f = p.before
    m = lambda i: f[M,i,8]
    start = z.Int("pool_when_dead")
    # The counter induction leaves both raw sums and the count at zero.
    # OI <= raw. The pool cannot fall during wind-down.
    dom = z.And(*p.domain,p.count==1,p.ix_len==1,p.ix[0,1]==16,p.owned,p.writable,p.length==472,
                p.meta[M]["lamports"]>0,f[M,0,4]==MKTP,f[M,4,1]==1,m(456)<p.clock,
                m(352)==0,m(336)==0,m(344)==0,m(320)<=m(336),m(328)<=m(344),
                m(360)+m(368)+m(392)+m(400)<MAX,start>=0,start<=m(360))
    prove("Exit resolves even if the last clearing left no claims",dom,z.And(
        p.ok,p.after[M,4,1]==2,p.after[M,416,8]==m(376),
        p.after[M,408,8]==least(m(360),m(376)),least(start,m(376))<=p.after[M,408,8]))
    def fields(state):
        return {"balances.status":state[M,4,1],
                **{"balances."+k:state[M,i,8] for k,i in
                   (("since",456),("pool",360),("gains",376),("numerator",408),("denominator",416))}}
    return observations(project,"exit_release",4,
        {"balances.key":key,"slot":p.clock,"starting_pool":start,**fields(f)},
        fields(p.after),None,dom,"Exit.PaidOut ratio")


def claim_state(source):
    # Covered gives enough pool before a claim, for any claiming order.
    pool,total,n,d,gain,pay = z.Reals("pool total num den gain pay")
    covered = z.And(pool>=0,total>=gain,gain>=0,n>=0,d>=n,total*n<=pool*d,
                    pay>=0,z.If(d==0,pay==0,pay*d<=gain*n))
    prove("Exit covered share fits",covered,z.And(pay<=gain,pay<=pool),"QF_NRA")
    p = Claim(source)
    _,effects,product,ratio = promises(p)
    wide,q = z.Ints("share_product share_floor")
    def read(expr):
        return linear(z.simplify(z.substitute(expr,(ratio,q),(product,wide))))
    f = p.before
    m = lambda i: f[R,i,8]
    gain = p.leg[64,8]
    share = z.If(m(416)==0,0,q)
    dom = z.And(*p.domain,p.ix[0,1]==17,p.ix[1,1]<8,p.length==904,
                p.meta[R]["lamports"]>0,p.meta[P]["lamports"]>0,
                f[R,0,4]==MKTP,f[P,0,4]==PFLO,f[R,4,1]==2,f[P,8,32]==f[R,16,32],
                p.leg[0,1]!=0,p.leg[1,1]==0,p.leg[16,32]==p.meta[R]["key"],
                p.leg[48,8]==0,p.leg[88,8]==0,gain<=m(376),m(408)<=m(416),
                f[P,104,8]+m(360)+m(368)+m(392)+m(400)<MAX,
                wide>=0,wide<=MAX**2,q>=0,q<=MAX**2,share<=gain,share<=m(360))
    step = read(z.And(p.ok,effects["Effect"],effects["Frame"]))
    return p,read,dom,step,share


def claim(project,source):
    p,read,dom,step,share = claim_state(source)
    f,gain = p.before,p.leg[64,8]
    m = lambda i: f[R,i,8]
    prove("Exit every covered claimant",dom,step)
    prove("Exit last covered claimant",z.And(dom,gain==m(376),gain>0),step)
    cleared = dict(p.clear)
    def fields(state,leg):
        return {"balances.capital":read(state[P,104,8]),"balances.gain":read(leg),
                **{"balances."+k:read(state[R,i,8]) for k,i in
                   (("pool",360),("owed",376),("numerator",408),("denominator",416))}}
    return observations(project,"exit_collect",5,
        {"balances.key":p.meta[P]["key"],"share":share,**fields(f,gain)},
        fields(p.after,cleared[64]),None,dom,"Exit fixed-ratio claim")


def choose(sources):
    choices = []
    for tag in (10,12):
        guards,_ = parse(sources[tag],tag,count_closes=tag==12)
        bounds,ok,_,free,total = decision(tag,guards,count_closes=tag==12)
        choices.append(ok)
    # Under DeadMarket the vault is strictly below most. If both
    # comparisons pass on equality choose 10, which never takes a thin lock.
    refresh,liquidate = choices
    prove("Exit chooses a debt gate",z.And(bounds,free<MAX),
          z.And(refresh==(total<=free),z.Implies(z.Not(refresh),liquidate)))
    # Each row pays at most the booked loss, then may forfeit a remaining
    # thin lock. The latter is bounded by its raw-basis threshold since
    # contractsUp <= rawBasis. Other losses cannot take this lock.
    initial,gains,unlocked = z.Ints("initial gains unlocked")
    old,post,fill,risk,used,forfeit,loss = z.Ints("old post fill risk used forfeit loss")
    payment = least(free,total)
    final = free-payment-fill
    dom = z.And(bounds,free<MAX,words(initial,gains,unlocked,old,post,fill),
               free==initial+unlocked+gains,final>=0,used>=0,
               loss==used+total,old+fill==post+used+forfeit+unlocked,
               risk>=forfeit,forfeit>=0,z.Implies(refresh,forfeit==0))
    prove("Exit loss and lockAtRisk",dom,z.And(
          initial+old+gains<=final+post+loss+z.If(total<=initial,0,risk),
          z.Implies(total<=initial,refresh)))
    a,b,mark,rate = z.Reals("contract_amount raw_amount price rate")
    prove("Exit risk value order",z.And(a>=0,a<=b,mark>=0,rate>=0),
          z.And(a*mark<=b*mark,a*rate<=b*rate),"QF_NRA")
    u,v = z.Ints("small big")
    prove("Exit risk rounds down",z.And(0<=u,u<=v),
          z.And(u/1000000<=v/1000000,u/10000<=v/10000))


def counts():
    # Each holder appears at most once per market. Every removed leg
    # consumes its units and one active count. The empty suffix leaves no
    # units or interest. This also handles an active market with zero OI.
    legs,raw,units,rest,oi = z.Ints("legs raw units rest oi")
    prove("Exit raw sum removes one leg",z.And(legs>0,units>0,rest>=0,raw==units+rest),
          z.And(raw-units==rest,legs-1>=0))
    prove("Exit zero units imply zero OI",z.And(raw==0,0<=oi,oi<=raw),oi==0)
    # NoGainCut bounds the sum *before* offsetting any loss. Each booking
    # can therefore use the full positive result without clipping.
    due,old,won,lost,tail = z.Ints("due old won lost tail")
    booked = z.If(old+won>=lost,old+won-lost,0)
    nxt = due-old+booked
    dom = z.And(words(due,old,won,lost),old<=due,tail>=0,due+won+tail<=MAX)
    prove("Exit NoGainCut head and suffix",dom,z.And(
        won<=MAX-due,words(nxt),nxt+tail<=MAX,nxt+old==due+booked))
    first,kept,added = z.Ints("first kept added")
    prove("Exit owedThen over holders",z.And(dom,first>=0,kept>=0,added>=0,
          due+kept==first+added),nxt+kept+old==first+added+booked)
    # One wind-down, one resolution. Per holder at most one walk,
    # one clear and one claim. Across a DEX walk once per holder and
    # allow at most two visits per position, including already resolved
    # markets. The signed withdrawals are outside this unsigned bound.
    n,m,calls,rows = z.Ints("holders markets calls rows")
    start,walk,clear,claim = z.Ints("start walk clear claim")
    bits = z.And(*(z.And(0<=x,x<=1) for x in (start,walk,clear,claim)))
    prove("Exit own calls",bits,start+walk+clear<=3)
    prove("Exit empty holder list",bits,start+1<=2)
    prove("Exit market induction",z.And(bits,n>=0,calls>=0,calls<=2+3*n),
          calls+walk+clear+claim<=2+3*(n+1))
    prove("Exit reopening induction",z.And(bits,n>=0,calls>=0,calls<=2*n),
          calls+walk+clear<=2*(n+1))
    prove("Exit DEX induction",z.And(m>=0,n>=0,calls>=0,calls<=2*m+18*n,
          rows>=0,rows<=8),calls+2+2*rows<=2*m+18*(n+1))
    prove("Exit recipient capacity for repeated payments",
          z.And(words(first,added,tail),added+tail<=first,words(old),old+first<=MAX),
          old+added+tail<=MAX)


def verify(project,history):
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    sources,refs = {},{}
    for tag in (10,12,13,14,16,17):
        key = str(tag)
        raw = (project/rows[key]["output"]).read_bytes()
        refs[key] = sha256(raw).hexdigest()
        require(refs[key]==history["selectors"][key]["source_sha256"],"Exit binding "+key)
        sources[tag] = raw.decode("ascii")
    wind(sources[14])
    choose(sources)
    counts()
    contracts = [clear(project,sources[13]),resolve(project,sources[16]),claim(project,sources[17])]
    return dict(source_sha256=refs,contracts=contracts,scope=__doc__,
                targets=["Exit."+x for x in ("OwnExitEver","NobodyStuckEver","MarketOpensAgain",
                                             "EverybodyLeavesADeadMarket","EverybodyLeavesTheDex")],
                history_proved=False,formal_equivalence=False)
