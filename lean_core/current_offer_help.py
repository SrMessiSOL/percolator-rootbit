"""TakeoverText.EveryPieceHelps and NoTinyPieces at the successful 15 row.

Use the Sane side and rate bounds, the positive mark, current loser index
and exact cached maintenance from the successful scan, the single accepted
request, and the same-side handover from the generated split. The taker
may already have a position. No TakerIsReady or vault bound is used.

These are compositional arithmetic implications. Apply the scalar results
of current_offer_limits and current_takeover at their exact multiplication,
floor and ceiling operands. The byte traversal, row identity and successful
call frame are supplied by the other Offer checks. No history, compiler or
executable equivalence is asserted.
"""
from hashlib import sha256
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_market_limits import OI, POS, NOTIONAL, high
from current_offer_limits import takeover, W
from current_takeover import movement, rates, positions
from current_takeover_path import values, held_and_fee
from source_offer import PINS, shape
from source_walk_close import Fragment

DEN = 10000
TARGETS = ["TakeoverText.EveryPieceHelps","TakeoverText.NoTinyPieces"]


def up(n,d):
    return (n+d-1)/d


def quantity(lines):
    # TakeoverSentences.amount_rule. Reuse the actual accepted piece
    # guard. The three thresholds come from the six checked shareUps.
    asks,held,priced,helps,enough,rate,fee = z.Ints(
        "asks held priced helps enough rate fee")
    small = z.If(rate <= fee,MAX,high(z.IntVal(1),high(priced,helps)))
    p = Fragment(lines[1369:1421],{59:held,"leg_value":asks,126:small,154:enough})
    q,need = p[163],p[161]
    domain = z.And(words(asks,held,priced,helps,enough,rate,fee),
                   held > 0,held <= OI,asks > 0,rate <= DEN,p.ok)
    prove("15 accepted amount rule",domain,z.And(*p.flags,small > 0,
          0 < q,q <= held,z.Implies(q < held,z.And(
          fee < rate,priced <= small,helps <= q,small <= q,small+q < held,
          z.Implies(need <= asks,enough <= q)))))


def remainder():
    # C is unchanged. On a partial handover the removal is ceil(qU/C)
    # and issuance is floor(qU/C). Thus U' is either U or U-1.
    c,u,x,h,q,t,a = z.Reals("C U raw held q removed issued")
    base = z.And(0 < c,c <= u,0 < x,x <= u,1 <= q,q+1 <= h,h <= c,
                 h*u <= x*c,x*c < (h+1)*u,
                 (t-1)*c < q*u,q*u <= t*c,a*c <= q*u,q*u < (a+1)*c)
    prove("15 floors before denominator change",base,z.And(
          a < t+1,t < a+2,t < x+1,a > q-1,
          z.Implies(c == u,z.And(t < q+1,a > q-1,h > x-1,h <= x))),
          "QF_NRA")
    ci,ui,ti,ai,qi = z.Ints("C U removed issued quantity")
    prove("15 post denominator stays at least OI",z.And(
          0 < ci,ci <= ui,ai <= ti,ti <= ai+1,
          z.Implies(ci == ui,z.And(ti == qi,ai == qi))),
          z.And(ci <= ui-ti+ai,ui-1 <= ui-ti+ai,ui-ti+ai <= ui))
    v = z.Real("post_units")
    # Work first in units of U. The division denominator can lose at
    # most one unit and the residual contract count is below C.
    rest = h-q
    scaled = (x-t)*c
    prove("15 remainder product before division",base,z.And(
          (rest-1)*u < scaled,scaled < (rest+1)*u,rest+1 <= c),"QF_NRA")
    n,b,f = z.Reals("remaining product post_floor")
    prove("15 one contract slack at changed denominator",z.And(
          n >= 1,n+1 <= v,0 < v,v <= u,u <= v+1,
          (n-1)*u < b,b < (n+1)*u,f*v <= b,b < (f+1)*v),
          z.And(n-2 < f,f < n+2),"QF_NRA")
    old,new = z.Reals("down up")
    prove("15 margin ceiling versus held floor",z.And(
          0 < v,old*v <= b,b < (old+1)*v,(new-1)*v < b,b <= new*v),
          z.And(old-1 < new,new < old+2),"QF_NRA")
    h,q,small,f,m,m2 = z.Ints("held q small left before_up after_up")
    cut = z.Bool("cut")
    # The lower bound also proves a partial accepted piece cannot empty
    # the row. A full close retires all units by the generated branch.
    partial = z.And(1 <= small,small <= q,small+q < h,h <= OI,
          h-q-2 < f,f < h-q+2,h <= m,m <= h+1,f <= m2,m2 <= f+1,
          z.Implies(z.Not(cut),z.And(m == h,m2 == h-q)))
    prove("15 NoTinyPieces and contracts_left",partial,z.And(
          small <= q,small <= f,0 < f,small <= m2,m2 <= OI+1,
          m2+q <= m+z.If(cut,2,0)))


def worth_enough():
    # For a nonsaturating shareUp, its only no-increment branch checks
    # low limbs. Equal low limbs really imply zero remainder because
    # the division remainder is strictly smaller than a word.
    n,p,k,l,d = z.Ints("product floor_product high floor_high denominator")
    floor = z.And(n >= 0,p >= 0,0 < d,d <= MAX,p <= n,n < p+d)
    prove("15 shareUp equal low limbs",z.And(floor,n-p == (k-l)*W),n == p)
    equal = z.Bool("same_low")
    prove("15 unsaturated shareUp covers numerator",z.And(
          floor,z.Implies(equal,n == p)),n <= z.If(equal,p,p+d))
    # If the outer result is below a possible piece count then it is
    # not MAX. Its inner value cannot have saturated either.
    q,mark,v,num,money,rate,value = z.Reals(
        "q mark value count money rate value_up")
    bounds = z.And(0 <= num,num <= q,q <= OI+1,0 < mark,mark <= 10**12,
                   v >= 0,v*POS <= num*mark,q*mark <= value*POS)
    prove("15 contractsFor excludes both saturation branches",bounds,
          z.And(num < MAX,v <= value,v < MAX),"QF_NRA")
    prove("15 worth_enough",z.And(0 <= v,v <= value,0 < rate,rate <= DEN,
          money >= 0,money*DEN <= v*rate),money*DEN <= value*rate,"QF_NRA")
    # Applied to priced at the remaining ceiling count, and helps or
    # enough at q. The former removes the minMm floor on the new row.
    minimum,share,prod = z.Ints("minimum rate_share product")
    prove("15 priced leaves a value-based margin",z.And(
          minimum*DEN <= prod,prod <= share*DEN),minimum <= share)


def share_falls():
    # TakeoverHelps.share_falls. Compare values first, before applying
    # any basis-point rate. A cut may return two contracts to the margin.
    n,r,q,mark = z.Reals("before remaining qty mark")
    for cut in (0,1):
        prove("15 scale contract bound "+str(cut),z.And(
              mark >= 0,r+q <= n+2*cut),r*mark+q*mark <= n*mark+2*cut*mark,"QF_NRA")
    x,y,w,m = z.Ints("before_product after_product quantity_product mark")
    cut = z.Bool("cut")
    rounding = 6+z.If(cut,2*(m/POS),0)
    prove("15 rounding covers the three value ceilings",z.And(
          m >= 0,x >= 0,y >= 0,w >= 0,y+w <= x+z.If(cut,2*m,0)),z.And(
          up(y,POS)+up(w,POS)+3 <= up(x,POS)+rounding,w/POS <= up(w,POS)))
    old,new,piece,low,rate,fee,extra,short = z.Reals(
          "before_value after_value piece_value piece_floor mmBps feeBps rounding short")
    scaled = z.And(0 <= fee,fee < rate,rate <= DEN,extra >= 6,short >= 0,
          low <= piece,new+piece+3 <= old+extra,
          (short+extra)*DEN <= piece*(rate-fee))
    prove("15 more margin than fee after both rates",scaled,
          new*rate+low*fee+(short+3)*DEN <= old*rate,"QF_NRA")
    a,b,nom,paid,short = z.Ints("before_product after_product fee_product paid short")
    prove("15 fee and margin rounding",z.And(
          b+nom+(short+3)*DEN <= a,paid <= nom/DEN),
          up(b,DEN)+paid+short+2 <= up(a,DEN))


def margin(lines):
    # Match both possible directions of the nonempty remainder to the
    # loser scan, using the *post* count and *post* denominator.
    old,new,x,y,minimum,fee,short = z.Ints(
        "old_contracts new_contracts before_share after_share minimum fee short")
    cut,cut2 = z.Bools("cut cut_after")
    extra = z.If(cut,up(old,2_000_000),0)
    extra2 = z.If(cut2,up(new,2_000_000),0)
    domain = z.And(words(old,new,x,y,minimum,fee,short),
                   old > 0,new > 0,old <= OI+1,new <= old+2,
                   z.Implies(cut2,cut),minimum <= y,x <= NOTIONAL,
                   y+fee+short+2 <= x)
    prove("15 cushion increases by at most one",domain,extra2 <= extra+1)
    scan = Fragment(lines[426:472],{57:z.IntVal(1),58:z.If(cut,0,1),61:old,65:x,
                    "read_16":minimum})
    for at,k in ((2836,0),(2980,40)):
        after = Fragment(lines[at:at+42],{545+5*(k//40):z.IntVal(0),560+k:z.If(cut2,0,1),
                         563+k:new,567+k:y,"read_16":minimum})
        prove("15 piece_helps at margin register "+str(578+k),domain,z.And(
              scan.ok,after.ok,scan[77] == high(minimum,x+extra),
              after[578+k] == y+extra2,after[578+k]+fee+short < scan[77]))


def record(lines):
    # Current entry on the loser's side. The aggregate owed at the
    # start of the second booking can be any word. Gains on either
    # side may be paid in the joint settlement without reducing a lock.
    index,x,gain,owed,net = z.Ints("index basis gain owed net_lock")
    # Extract whole SSA blocks by their declarations. The loser's
    # booking can be first or second, with an arbitrary owed total
    # including any change made by the first booking.
    from current_trading import chunk
    for long in (True,False):
        d = 159+52*int(long)
        i = int(long)
        start = 187+7*i
        env = {start+2:index,232+2*i:index,235+i:x,start+3:gain,start+6:net,
               (273 if long else "read_8"):owed}
        b = Fragment(chunk(lines,80+d,67)+chunk(lines,103+d,50)+chunk(lines,121+d,18),env)
        prove("15 quiet loser retains lock "+str(long),
              z.And(words(index,x,gain,owed,net),gain<=owed),
              z.And(b.ok,*b.flags,b[121+d] == net,b[122+d] == gain))
    old,lock,other,nominal,cap,m1,m2,free,left,right = z.Ints(
        "old lock other nominal cap first_mm second_mm remaining_cash left_paid right_paid")
    long = z.Bool("long")
    fee = least(nominal,cap)
    direction = z.If(long,1,0)
    p = Fragment(lines[1441:1463]+lines[1499:1505]+lines[1541:1547],
        {52:direction,175:nominal,181:cap,"read_41":lock,"read_34":other})
    # Arbitrary nonnegative paid amounts and free balance after netting.
    # Only require that both checked additions accepted on this execution.
    # The joint payment block adds the respective paid amounts to
    # the retained locks (current_offer_index.payment).
    f = Fragment(lines[2914:2932]+lines[3058:3076]+lines[3213:3219]+
            lines[3225:3231]+lines[3354:3372]+lines[3378:3384],
            {370:p[193]+left,371:p[200]+right,186:p[186],193:p[193],
             200:p[200],578:m1,618:m2,695:free})
    mm = z.If(long,m2,m1)
    domain = z.And(words(old,lock,other,nominal,cap,m1,m2,free,left,right),
            lock < old,cap <= lock,p[193]+left <= MAX,p[200]+right <= MAX)
    prove("15 loser clipping and final top-up",domain,z.And(
          p.ok,f.ok,p[183] == fee,fee <= lock,f[668] == mm,
          f[670] == least(lock-fee,mm),f[670] <= f[717],f[717] <= mm))
    # For every partial piece apply piece_helps with short=0. If
    # need<=asks, apply it with short equal to the entire old deficit.
    asks,need = z.Ints("asks needed")
    short = z.If(need <= asks,old-lock,0)
    prove("15 EveryPieceHelps at final lock",z.And(
          domain,words(asks,need),mm+fee+short < old),z.And(
          f[668]-f[717] < old-lock,z.Implies(need <= asks,f[717] == f[668])))
    for at,line in ((3584,"market.rawBasisLong = calc394"),
                    (3586,"market.rawBasisShort = calc414"),
                    (3603,"store64(tail(loser), tail_1 + 0, fn5_calc5)"),
                    (3604,"store64(tail(loser), tail_1 + 48, fn5_calc6)"),
                    (3607,"store64(tail(loser), tail_1 + 72, calc668)"),
                    (3609,"store64(tail(loser), tail_1 + 88, calc717)")):
        require(lines[at] == line,"15 final piece store "+str(at))


def verify(project,history):
    module,pin = PINS[15]
    raw = (project/(module.lower()+".root")).read_bytes()
    require(sha256(raw).hexdigest() == pin == history["selectors"]["15"]["source_sha256"],
            "15 piece source")
    source = raw.decode("ascii")
    shape(15,source)
    lines = [re.sub(r" else \d+$"," else 34",s.strip()).replace("step_","")
             .replace("fn2_calc","calc") for s in source.splitlines()]
    # The accepted quantity and post raw units are actual observations,
    # including a flat loser after a full close and a nonempty taker.
    piece = takeover(project,lines)
    movement(lines)
    rates(lines)
    units = positions(project,lines)
    held_and_fee(lines)
    values(lines)
    quantity(lines)
    remainder()
    worth_enough()
    share_falls()
    margin(lines)
    record(lines)
    return dict(selector=15,source_sha256=pin,targets=TARGETS,scope=__doc__,
                contracts=[piece,units],formal_equivalence=False)
