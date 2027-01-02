"""PortfolioText.OneOfThemWorks (15), at the decoded two-pass source boundary.

Use the audit hypotheses as finite projections on the caller's eight slots
and the respective markets. In particular use Sane on the singleton list
of portfolios, and VaultCovers on the portfolio plus those markets, once
each. The strict vault bound is essential. The proof gives Refresh for no
Broke position and CloseBroken for some Broke position when every such
market winds down or has an active young price. The two implications
leave other successful cases unrestricted.

The projected record predicates, ordered permutation and loader facts are
premises. The proof does not derive them from arbitrary histories. Assume
the declared writable roles, stable clock and identity, byte layout, scalar
and store semantics and the usual exact widened products and Euclidean
quotients. Bounds and refusal guards are obligations, including those at
the cuts. No assertion of equivalence with Lean, the compiler, SVM or ELF.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import BPS, MAX, SCALE, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
import current_walk_call as call
from rootbit_observations import observations
from source_market import fits
import source_walk as walk
from source_walk_close import Fragment, threshold
from walk_call_composition import Builder


# Percolator/Layout.lean, Positions.Limits and Positions.Sane.
OI = 10**13
RAW = 10**16
NOTIONAL = 10**17
CAP = 2**57
B = MAX+1
DEN = SCALE*10000
N = z.IntVal
Z = N(0)
v = z.Int


def maximum(a,b):
    return z.If(a >= b,a,b)


def observed(project, name, count, inputs, before, after, domain, guard, label):
    def fields(row):
        return {"balances."+key:value for key,value in row.items()}
    return observations(project, "walk_witness_"+name, count,
        {**inputs,"balances.key":Z,**fields(before)}, fields(after), None,
        z.And(domain,guard), "OneOfThemWorks "+label, admission=(domain,guard))


def obligation(rules, name, facts, *effects, suffix=""):
    # Take the actual domain and interpreted guard of the same transition
    # used by Builder.compose. Builder.record separately checks the native
    # guard in both directions and observations checks the full post-state.
    _, domain, guard, _, _ = rules[name]
    prove("OneOfThemWorks "+name+" "+suffix, facts, z.And(domain,guard,*effects))


def post(rules, name):
    return rules[name][4]


def at(rules, name, **values):
    terms, domain, guard, _, after = rules[name]
    require(terms.keys()==values.keys(), "incomplete instantiation "+name)
    bindings = [(term,values[key]) for key,term in terms.items()]
    def sub(expr):
        return z.substitute(expr,*bindings)
    return z.And(sub(domain),sub(guard)), {k:sub(x) for k,x in after.items()}


def projection():
    # Project Sane's heldIn clauses at ps=[portfolio], leaving the sum of
    # any other summands arbitrary and nonnegative. No additional
    # per-position bound is required on reading the selected market.
    side,units,own,legs,gain,owed = z.Ints("side units own legs gain owed")
    rest,other_gains,other_units = z.Ints("other_legs other_gains other_units")
    sane = z.And(words(units,own,legs,gain,owed),z.Or(side==0,side==1,side==2),
        (side==0)==(units==0),rest>=0,other_gains>=0,other_units>=0,
        gain+other_gains<=owed,call.bit(side!=0)+rest<=legs,
        z.Implies(side!=0,units+other_units<=own))
    prove("OneOfThemWorks singleton heldIn",sane,z.And(units<=own,gain<=owed,
        z.Implies(side!=0,legs>0),z.Implies(side==0,units==0)))

    # Represent the permutation by an incidence matrix. Its row sums are
    # occupancy bits, and its column sums indicate the passed markets.
    # With each entry weighted by a field of the matching leg, the same
    # identity transfers sums of locks, releases and debts. Only equality
    # of row and column totals is needed, so even signed weights work.
    matrix = [z.IntVector("links_"+str(i),8) for i in range(8)]
    rows = [z.Sum(row) for row in matrix]
    columns = [z.Sum([row[i] for row in matrix]) for i in range(8)]
    prove("OneOfThemWorks reindex weighted positions",z.BoolVal(True),
          z.Sum(rows)==z.Sum(columns))
    count = v("market_count")
    occupied = z.IntVector("active_slots",8)
    # A permutation of a filtered eight-element list has at most eight
    # members. Zero-pad the account side, not the physical slot list.
    incidence = z.And(count>=0,count<=8,*(fits(a,1) for a in occupied),
        *(s==call.bit(a!=0) for s,a in zip(rows,occupied)),
        *(s==call.bit(i<count) for i,s in enumerate(columns)))
    prove("OneOfThemWorks permutation cardinality",incidence,
        count==z.Sum([call.bit(a!=0) for a in occupied]))

    j,k,mj,mk = z.Ints("j k id_j id_k")
    ordered = z.And(words(mj,mk),mj>0,mk>0,0<=j,j<8,0<=k,k<8,
        z.Implies(j<k,mj<mk),z.Implies(k<j,mk<mj),z.Implies(j==k,mj==mk))
    prove("OneOfThemWorks older is the strict market prefix",ordered,
          z.And((j<k)==(mj<mk),(j==k)==(mj==mk)))


def headers(rules, tag):
    # DexOf and PortfolioOf give markers, length and the link; Sane
    # supplies rent. Perm gives exactly one account per nonempty slot.
    flags = z.IntVector("occupied",8)
    count = z.Sum([call.bit(a!=0) for a in flags])
    dex,lam,rent,capital = z.Ints("dex dex_sol rent capital")
    inputs = z.And(*(fits(a,1) for a in flags), fits(dex,32), v("link")==dex,
        words(lam,rent,capital), lam>0,rent>0, v("magic")==1480934480,
        v("marker")==1330398800,v("length")==904,v("wire")==tag,v("count")==count)
    first = post(rules,"entry")
    obligation(rules,"entry",inputs,count<=8,first["free"]==capital,
               first["debt"]==0,first["previous"]==0,suffix=str(tag))

    # Pick any one key of that permutation. Its matching slot exists.
    # Sane identifies the number via MarketOf and excludes a second one.
    # Pairwise (<) gives the cursor inequality, even from zero by Limits.
    active,ids,keys = (z.IntVector(k,8) for k in ("active","id","key"))
    sought,target,previous = z.Ints("sought target previous")
    market = z.And(fits(dex,32),fits(target,32),v("linked")==dex,
        words(rent,sought,previous,*ids),rent>0, v("marker")==1347701581,
        sought>previous, *(fits(k,32) for k in keys), *(fits(a,1) for a in active))
    hits = [z.And(a!=0,n==sought) for a,n in zip(active,ids)]
    cursor = post(rules,"visit")
    for i in range(8):
        unique = z.And(hits[i],keys[i]==target,*(z.Not(hits[j]) for j in range(8) if j!=i))
        obligation(rules,"visit",z.And(market,unique),
                   cursor["offset"]==96*i,cursor["previous"]==sought,suffix=str(i))
    # Earlier writes affect only an older market's row. A clear zeroes
    # active, a survivor leaves it and the number unchanged. Either keeps
    # every hit for this and later iterations, even across sparse layouts.
    a,mid,old,cleared = z.Ints("a mid old cleared")
    newer = z.And(fits(a,1),words(mid,old,sought),old<sought,
                  z.Or(cleared==0,cleared==1))
    changed = z.And(a!=0,mid==old,cleared==1)
    prove("OneOfThemWorks later matches survive earlier writes",newer,z.And(
        z.And(z.If(changed,0,a)!=0,z.If(changed,0,mid)==sought)==z.And(a!=0,mid==sought),
        z.Implies(mid==sought,mid!=old)))


def wide_moves(lines):
    # Signed resultOf is floor division, including negative moves. Use
    # independent exact products at the two multiply sites. All products
    # of two words lie in this range and only one direction can be nonzero.
    side,last,status,short,long,oi_s,oi_l,raw_s,raw_l = z.Ints(
        "leg_side entry_k state short_k long_k oi_short oi_long raw_short raw_long")
    read = Fragment(lines[52:56]+lines[59:63]+lines[83:95]+lines[97:101]+lines[103:107],
        {1:side,3:last,7:status,8:short,9:long,26:oi_s,27:oi_l,29:raw_s,30:raw_l})
    prove("OneOfThemWorks actual side and index projections",z.And(
        fits(side,1),fits(status,1),words(last,short,long,oi_s,oi_l,raw_s,raw_l)),
        z.And(read.ok,read[23]==call.bit(status==0),
              read[25]==z.If(side==0,last,z.If(side==1,long,short)),
              read[28]==z.If(side==1,oi_l,oi_s),read[31]==z.If(side==1,raw_l,raw_s)))
    prev,index = z.Ints("entry_index current_index")
    moves = Fragment(lines[129:145]+lines[159:175],{3:prev,25:index})
    prove("OneOfThemWorks signed moves", words(prev,index), z.And(
        moves.ok,moves[44]==walk.excess(index,prev),moves[52]==walk.excess(prev,index),
        z.Or(moves[44]==0,moves[52]==0)))
    units,rise,fall = z.Reals("units_real rise_real fall_real")
    prove("OneOfThemWorks widened signed products",
          z.And(0<=units,units<=MAX,0<=rise,rise<=MAX,0<=fall,fall<=MAX,
                z.Or(rise==0,fall==0)),
          z.And(units*rise<=MAX**2,units*fall<=MAX**2,
                units*rise-units*fall==units*(rise-fall),
                z.Or(units*rise==0,units*fall==0),
                z.Implies(units==0,z.And(units*rise==0,units*fall==0))),"QF_NRA")
    product = v("wide_product")
    for begin,end,delta,dest in ((145,159,44,49),(175,189,52,57)):
        site = f"u128(calc2) * u128(calc{delta})"
        block = lines[begin:end]
        require(sum(s.count(site) for s in block)==2,"price product changed")
        clipped = Fragment([s.replace(site,"u128(product)") for s in block],{"product":product})
        prove("OneOfThemWorks price quotient "+str(dest),
            z.And(0<=product,product<=MAX**2),
            z.And(clipped.ok,clipped[dest]==least(product/DEN,MAX)))
    # The low-limb equality is an exact remainder test until saturation:
    # the two full numbers differ by less than DEN < B.
    q,r = z.Ints("quotient remainder")
    low = Fragment([s.replace("u128(calc2) * u128(calc52)","u128(product)")
                    for s in lines[189:195]],{57:q,"product":product})
    prove("OneOfThemWorks both low limbs fit even on saturation",
        z.And(words(q),0<=product,product<=MAX**2),
        z.And(low.ok,low[58]==call.bit(q==MAX)))
    prove("OneOfThemWorks low limb remainder",
        z.And(words(q),0<=r,r<DEN,product==q*DEN+r),
        z.And(low.ok,(low[59]==low[60])==(r==0)))
    a,b = z.Ints("low_base low_product")
    rounded = Fragment(lines[195:216],{57:q,58:call.bit(q==MAX),59:a,60:b})
    prove("OneOfThemWorks loss rounding",words(q,a,b),
        z.And(rounded.ok,rounded[65]==least(MAX,q+call.bit(a!=b))))
    # Join the two cases. On the clipped branch no remainder test is
    # needed, even if the difference of the full products exceeds a limb.
    floor = least(product/DEN,MAX)
    prove("OneOfThemWorks clipped ceiling",z.And(0<=product,product<=MAX**2),
          z.And(z.Implies(floor<MAX,product==floor*DEN+product%DEN),
                least(MAX,floor+call.bit(product%DEN!=0))==least(MAX,(product+DEN-1)/DEN)))
    p,n,owed = z.Ints("positive_product negative_product owed")
    signed = (p-n)/DEN
    result = maximum(-MAX,least(signed,MAX-owed))
    up,down = least(p/DEN,MAX),least((n+DEN-1)/DEN,MAX)
    prove("OneOfThemWorks resultOf with the aggregate cap",
        z.And(0<=p,p<=MAX**2,0<=n,n<=MAX**2,z.Or(p==0,n==0),words(owed)),
        z.And(words(up,down),z.Or(up==0,down==0),result==least(up,MAX-owed)-down,
              z.Implies(z.And(p==0,n==0),z.And(up==0,down==0))))


def wide_limits(lines):
    # Positions.Sane on a singleton portfolio gives units <= sideUnits.
    # Limits gives sideContracts <= sideUnits, including zero-contract
    # sides. Bound each quotient before narrowing, not after success.
    require(lines[341]=="let calc90:u128 = (u128(calc2) * u128(calc28) + u128(calc31 - 1)) / u128(calc31)"
            and lines[1376]==lines[341].replace("calc90","calc184")
            and lines[1618]=="let calc246:u128 = u128(calc2) * u128(calc28) / u128(calc31)",
            "contract quotient changed")
    units,raw,oi,mark = z.Reals("u_real raw_real oi_real mark_real")
    facts = z.And(0<=units,units<=raw,raw<=RAW,0<=oi,oi<=raw,oi<=OI)
    numerator = units*oi
    prove("OneOfThemWorks contractsUp and contracts numerators",facts,z.And(
          z.Implies(raw<=oi,units<=oi),
          z.Implies(raw>oi,z.And(raw>0,numerator<=oi*raw,
             numerator+raw-1<(oi+1)*raw,numerator+raw-1<2**128))),"QF_NRA")
    # q*den <= numerator is the lower division inequality. It suffices
    # for both floors (contracts) and ceilings (contractsUp).
    quotient = z.Real("contracts_real")
    prove("OneOfThemWorks both conversions cannot exceed open interest",
        z.And(facts,raw>=1,0<=quotient,quotient*raw<=numerator+raw-1),
        quotient<oi+1,"QF_NRA")
    # Now instantiate all three emitted blocks, retaining their branch,
    # denominator guards and u128-to-u64 tests. The integral quotient is
    # strictly below oi+1 by the two division inequalities above.
    u,r,o,q = z.Ints("leg_units side_raw side_oi exact_quotient")
    sane = z.And(words(u,r,o),u<=r,o<=r,r<=RAW,o<=OI,0<=q,q<o+1)
    for start,wide,out in ((332,90,92),(1367,184,186),(1609,246,248)):
        body = list(lines[start:start+14])
        body[9] = f"let calc{wide}:u128 = quotient"
        convert = Fragment(body,{2:u,31:r,28:o,"quotient":q})
        prove("OneOfThemWorks emitted contract conversion "+str(out),sane,
              z.And(convert.ok,convert[out]==z.If(r<=o,u,q),convert[out]<=o))
    prove("OneOfThemWorks open worth bounds margin and threshold",
        z.And(0<=quotient,quotient<=oi,0<=mark,oi*mark<=NOTIONAL*SCALE),
        z.And(0<=quotient*mark,quotient*mark<=NOTIONAL*SCALE),"QF_NRA")
    amount,rate = z.Reals("amount_real rate_real")
    prove("OneOfThemWorks bounded rate products",
        z.And(0<=amount,amount<=MAX,0<=rate,rate<=BPS),
        z.And(0<=amount*rate,amount*rate<=amount*BPS,amount*rate+BPS-1<2**128),"QF_NRA")
    # The scalar bounds cover ceil(value), both margin ceilings, the
    # floor for leastOf, and the ceiling on loans, including maxFront=0.
    fee,move,maintenance,initial,front = z.Ints("fee move mm_bps im_bps front_bps")
    prove("OneOfThemWorks rates from Limits",z.And(
        words(fee,move,maintenance,initial,front),fee<=maintenance,
        maintenance<=initial,initial<=BPS,move<=1500,front<=BPS),
        z.And(least(fee,move)<=BPS,maintenance<=BPS,initial<=BPS,front<=BPS))
    p,c,m = z.Ints("product charge money")
    prove("OneOfThemWorks maintenance and initial rate ceilings",
        z.And(0<=p,p<=NOTIONAL*SCALE,0<=c,c<=((p+SCALE-1)/SCALE)*BPS),
        z.And((p+SCALE-1)/SCALE<=NOTIONAL,(c+BPS-1)/BPS<=NOTIONAL,
              p<(MAX+1)*SCALE,c<(MAX+1)*BPS))
    prove("OneOfThemWorks cross margin lending limit",z.And(
        words(m),0<=p,p<=m*BPS),z.And(words(p/BPS),p/BPS<=m))
    cross,lent = z.Ints("cross lent")
    loan = Fragment(lines[476:498],{81:cross,84:lent})
    prove("OneOfThemWorks actual lending base",words(cross,lent),
          z.And(loan.ok,loan[132]==least(cross+lent,MAX)))
    threshold(lines)


def settlement(rules):
    # The result cap uses max(owed,gain) = owed by Sane. Sane on the
    # singleton portfolio gives this pointwise bound even for a flat claim.
    gain,owed,locked,rise,fall = z.Ints("gain owed locked rise fall")
    side = v("side")
    sane = z.And(words(gain,owed,locked,rise,fall),gain<=owed,z.Or(rise==0,fall==0),
                 fits(side,1),z.Implies(side==0,z.And(locked==0,rise==0,fall==0)))
    net = gain + least(rise,MAX-owed) - fall
    loss = maximum(-net,0)
    booked = post(rules,"book")
    obligation(rules,"book",sane,
        booked["gain"]==maximum(net,0),booked["owed"]==owed-gain+booked["gain"],
        booked["gain"]<=booked["owed"],booked["lock"]==walk.excess(locked,loss),
        booked["used"]+booked["lock"]==locked,booked["due"]==walk.excess(loss,locked),
        z.Implies(booked["used"]>0,booked["gain"]==0),
        z.Implies(booked["due"]>0,z.And(side!=0,booked["lock"]==0,booked["gain"]==0)))

    pool,cross,lent,used = z.Ints("pool cross lent used")
    collected = post(rules,"collect")
    room = z.And(words(pool,cross,lent,used),pool+cross+used<MAX)
    obligation(rules,"collect",room,
        collected["pool"]+collected["cross"]==pool+cross+used,
        collected["cross"]+collected["lent"]==cross+lent,
        z.Implies(used==0,z.And(*(collected[k]==v(k) for k in collected))))

    # The quotient is at most min(cross+lent,MAX) by Limits.maxFrontBps.
    # Lending may already exceed this quotient; then no new loan is made.
    ceiling,status = z.Ints("ceiling_low status")
    payment = post(rules,"pay")
    paying = z.And(words(pool,cross,lent,gain,owed,ceiling),pool+cross<MAX,
                   gain<=owed, fits(status,1), v("ceiling_high")==0)
    funds = pool+least(cross,walk.excess(ceiling,lent))
    amount = z.If(status!=0,0,z.If(owed<=funds,gain,walk.excess(pool,owed-gain)))
    obligation(rules,"pay",paying,
        payment["paid"]==amount,payment["paid"]<=gain,
        payment["pool"]+payment["cross"]+payment["paid"]==pool+cross,
        payment["gain"]+payment["paid"]==gain)
    # Positions.payable uses the original pool. If a loss touched the
    # lock then both the original and updated payable expressions are zero.
    p0,c0,l0 = z.Ints("old_pool old_cross old_lent")
    initial = p0+least(c0,walk.excess(ceiling,l0))
    audit = z.If(status!=0,0,z.If(owed<=initial,gain,walk.excess(p0,owed-gain)))
    prove("OneOfThemWorks payable before or after collection",
        z.And(paying,words(p0,c0,l0,used),pool+cross==p0+c0+used,
              cross+lent==c0+l0,z.Implies(used>0,gain==0),
              z.Implies(used==0,z.And(pool==p0,cross==c0,lent==l0))),
        amount==audit)

    # The actual two narrowed quotients are in [0, NOTIONAL]. Even
    # adding the largest possible cushion leaves a row below 2^57.
    units,basis,oi,contracts,minimum = z.Ints("units basis oi contracts minimum")
    vh,vl,sh,sl = z.Ints("value_high value_low share_high share_low")
    bounded = z.And(words(units,basis,oi,contracts,minimum,vh,vl,sh,sl),
        units<=basis,contracts<=oi,oi<=OI,basis<=RAW,0<minimum,minimum<=NOTIONAL,
        vh*B+vl<=NOTIONAL,sh*B+sl<=NOTIONAL)
    cushion = z.If(basis<=oi,0,(contracts+1999999)/2000000)
    for kind in ("mm","im"):
        margin = post(rules,kind)["margin"]
        obligation(rules,kind,bounded,
            margin==z.If(units==0,0,maximum(sl+cushion,minimum)),margin<=CAP)
    left,mm,paid,due,free,debt = z.Ints("left mm paid due free debt")
    kept = least(left,mm)
    credit = left-kept+paid
    look = post(rules,"look")
    obligation(rules,"look",z.And(words(left,mm,paid,due,free,debt),free+credit<MAX),
        look["kept"]==kept,look["free"]==free+credit,look["debt"]==least(debt+due,MAX))
    # Eliminate the three intermediate cash balances using exactly the
    # equalities proved above. The decomposition holds per visited market.
    p1,c1,p2,c2,buffer = z.Ints("p1 c1 p2 c2 buffer")
    residual = p2+c2+buffer+kept
    before = pool+cross+buffer+locked
    prove("OneOfThemWorks one market reserve and contribution",z.And(
        words(pool,cross,buffer,locked,p1,c1,p2,c2,left,mm,paid,used),
        used+left==locked,p1+c1==pool+cross+used,p2+c2+paid==p1+c1,before<MAX),
        z.And(words(credit,residual),credit+residual==before))


def first_handoff(rules):
    # Pass the real first-pass results to the next guards. At market i,
    # free is capital plus previous credits, and the entire current market
    # with this lock still fits next to it (decision's prefix inequality).
    free,pool,cross,lent,buffer,locked,gain,owed,rise,fall = z.Ints(
        "free pool cross lent buffer locked gain owed rise fall")
    before = free+pool+cross+buffer+locked
    start = z.And(words(free,pool,cross,lent,buffer,locked,gain,owed,rise,fall),
                  before<MAX,gain<=owed,z.Or(rise==0,fall==0))
    booking,b = at(rules,"book",rise=rise,fall=fall,locked=locked,owed=owed,gain=gain)
    collect,c = at(rules,"collect",pool=pool,cross=cross,lent=lent,used=b["used"])
    prove("OneOfThemWorks book and collect on one market",start,z.And(
        booking,collect,free+c["pool"]+c["cross"]+buffer+b["lock"]==before,
        b["gain"]<=b["owed"],c["cross"]+c["lent"]==cross+lent))

    # Generalize only the just-proved balance and gain inequalities.
    # Pool and cross now denote the two post-collection balances.
    left,mm,due,debt,status,ceiling = z.Ints("left mm due debt status ceiling_low")
    after_collection = free+pool+cross+buffer+left
    ready = z.And(words(free,pool,cross,lent,buffer,left,gain,owed,mm,due,debt,ceiling),
                  after_collection<MAX,gain<=owed,fits(status,1))
    pay,p = at(rules,"pay",pool=pool,cross=cross,lent=lent,gain=gain,owed=owed,
               status=status,ceiling_high=Z,ceiling_low=ceiling)
    look,l = at(rules,"look",left=left,mm=mm,paid=p["paid"],free=free,due=due,debt=debt)
    reserve = p["pool"]+p["cross"]+buffer+l["kept"]
    prove("OneOfThemWorks payment and free carry on one market",ready,z.And(
        pay,look,l["free"]>=free,l["free"]+reserve==after_collection,
        l["debt"]==least(debt+due,MAX),l["kept"]==least(left,mm)))


def accounts():
    # VaultCovers specialized to portfolio :: orderedMarkets. Portfolio
    # and market sizes differ; one key cannot have two market numbers.
    # Thus this list has no duplicates. SumsExact gives the header lock.
    # Inactive rows and absent markets have zero summands.
    vault,capital,locked = z.Ints("vault capital header_locked")
    fees,locks,pools,cross,buffers = (z.IntVector(n,8) for n in
                                    ("fees","locks","pools","crosses","buffers"))
    market = [pools[i]+cross[i]+buffers[i] for i in range(8)]
    owed = capital + locked + z.Sum(market) + z.Sum(fees)
    facts = z.And(words(vault,capital,locked,*fees,*locks,*pools,*cross,*buffers),
                  vault<MAX,locked==z.Sum(locks),owed<=vault)
    credit,reserve = z.IntVector("credits",8),z.IntVector("reserves",8)
    for i in range(8):
        prove("OneOfThemWorks market "+str(i)+" fits before settlement",facts,
              locks[i]+market[i]<=vault)
    partition = [locks[i]+market[i]==credit[i]+reserve[i] for i in range(8)]
    gross = capital+z.Sum(credit)
    prove("OneOfThemWorks VaultCovers bounds the pass",z.And(
        facts,words(*credit,*reserve),*partition),gross+z.Sum(reserve)<=vault)
    return vault,capital,credit,reserve


def decision(project, both):
    vault,capital,credit,reserve = accounts()
    due = z.IntVector("dues",8)
    total = z.Sum(due)
    gross = capital+z.Sum(credit)
    remaining = z.Sum(reserve)
    facts = z.And(words(vault,capital,*credit,*reserve,*due),vault<MAX,
                  gross+remaining<=vault)
    # The order and permutation imply that sum(debt,older) is this
    # prefix, with zero contributions from absent markets.
    missing = []
    for i in range(8):
        prefix = capital+sum(credit[:i])
        older = sum(due[:i],Z)
        available = walk.excess(gross,older)
        short = walk.excess(due[i],available)
        missing.append(short)
        prove("OneOfThemWorks prefix "+str(i),facts,z.And(
            prefix+credit[i]+reserve[i]<=vault,available+reserve[i]<=vault,
            least(least(older,MAX)+due[i],MAX)==least(older+due[i],MAX),
            available-least(available,due[i])==walk.excess(gross,older+due[i]),
            short==due[i]-least(available,due[i]),
            z.Or(older>gross,short>0)==(older+due[i]>gross)))
    broke = z.Or(*(m>0 for m in missing))
    prove("OneOfThemWorks some Broke iff debt exceeds free",facts,broke==(total>gross))
    # Both checks consume the same actual saturated carry. In particular
    # the refresh guard debt<most is proved using tokens<most, not assumed.
    debt = least(total,MAX)
    refresh,ten = at(both[10],"gate",free=gross,total=debt)
    close,twelve = at(both[12],"gate",free=gross,total=debt)
    prove("OneOfThemWorks refresh without a broken position",
          z.And(facts,total<=gross),z.And(refresh,ten["spare"]==gross-total))
    prove("OneOfThemWorks close with a broken position",
          z.And(facts,total>gross),z.And(close,twelve["spare"]==0,z.Not(refresh)))
    walk.sat("OneOfThemWorks saturated debt and several shortfalls",
             facts,total>MAX,missing[0]>0,missing[1]>0)
    walk.sat("OneOfThemWorks unsaturated tie",facts,gross==total,gross>0,refresh,close)
    witness = z.If(refresh,10,12)
    selected = z.If(refresh,ten["spare"],twelve["spare"])
    inputs = {f"c{i}":x for i,x in enumerate(credit)}
    inputs.update(reserve=remaining,vault=vault,debt=debt)
    return observed(project,"choice",4,inputs,dict(capital=capital,free=Z,spare=Z,chosen=Z),
        dict(capital=capital,free=gross,spare=selected,chosen=witness),
        facts,z.Or(refresh,close),"bounded gross and witness operation")


def second(project,rules,tag):
    free,due,spare,kept,mm,pool,cross,lent,buffer = z.Ints(
        "free due spare kept mm pool cross lent buffer")
    # The reserve was established at settlement. 'free' is now the gross
    # minus older payments. Top-ups are tracked separately in 'spare'.
    funds = z.And(words(free,due,spare,kept,mm,pool,cross,lent,buffer),kept<=mm,mm<=CAP,
                  pool+cross+buffer+kept+free<MAX)
    step = post(rules,"step")
    paid = least(free,due)
    lock = kept+least(spare if tag==10 else Z,mm-kept)
    obligation(rules,"step",funds,
        step["free"]==free-paid,step["missing"]==due-paid,
        step["pool"]+step["cross"]==pool+cross+paid,step["lock"]==lock,lock<=mm,
        step["pool"]+step["cross"]+buffer+kept<MAX, suffix=str(tag))

    if tag==10:
        return
    status,mark,last,age,now = z.Ints("status mark last age now")
    oracle = z.Or(status==1,z.And(status==0,mark>0,now<=last+age))
    time = z.And(fits(status,1),words(mark,last,age,now))
    held = step["pool"]+step["cross"]+buffer+step["lock"]
    side = v("side")
    # Every unpaid suffix here is Call.missing because the older
    # payments were subtracted by the exact prefix recurrence above.
    prove("OneOfThemWorks Broke hands off to the closure preconditions",
          z.And(funds,time,fits(side,1),z.Implies(due>0,side!=0),
                z.Implies(due>free,oracle)),
          z.And(held<MAX,z.Implies(step["missing"]>0,z.And(oracle,side!=0))))
    return observed(project,"debt",3,
        dict(due=due,pool=pool,cross=cross,buffer=buffer,kept=kept,state=status,mark=mark,
             elapsed=walk.excess(now,last),age=age),
        dict(free=free,paid=Z,missing=Z,held=Z),
        dict(free=step["free"],paid=free-step["free"],missing=step["missing"],held=held),
        z.And(funds,time),z.Implies(step["missing"]>0,oracle),"next debt and price condition")


def closing(rules):
    status,side,mark,now,last,age,threshold_word,lock,unpaid,missing = z.Ints(
        "status side mark now last age threshold lock unpaid missing")
    # Broke implies nonflat by the signed-move and book lemmas; the
    # audit's oracle hypothesis is only about those particular legs.
    young = z.And(mark>0,now<=last+age)
    oracle = z.Or(status==1,z.And(status==0,young))
    fields = z.And(fits(side,1),fits(status,1),
                   words(mark,now,last,age,threshold_word,lock,unpaid,missing))
    required = z.And(fields,z.Implies(missing>0,z.And(oracle,side!=0)))
    thin = z.And(side!=0,missing==0,unpaid==0,z.Or(lock==0,lock<threshold_word),
                 status==0,young)
    trigger = post(rules,"trigger")
    action = trigger["attempt"]
    obligation(rules,"trigger",required,
        action==call.bit(z.Or(missing>0,thin)),
        z.Implies(action==1,z.And(side!=0,oracle)),
        z.Implies(z.And(action==1,missing==0),status==0))
    # The same charge can be checked even in the no-buffer fallback.
    # The bound on legs is the nonflat summand of heldIn with ps=[p].
    units,since,index,had,own,opposite,other,buffer,legs = z.Ints(
        "units since index had own opposite other buffer legs")
    mm,im,cross,pool,lent,free,closed,n = z.Ints("mm im cross pool lent free closed n")
    mkt = z.And(words(units,since,index,had,own,opposite,other,buffer,legs,
                      mm,im,cross,pool,lent,free,closed,n),n<8,units<=own,closed<=had,
                z.Implies(side!=0,legs>0),pool+cross+buffer+lock<MAX)
    terms,_,_,_,_ = rules["close"]
    # Substitute the generated trigger expression, never an abstract
    # "attempt succeeds" hypothesis, into the actual stale and math guards.
    args = {k:x for k,x in terms.items()}
    args["attempt"] = action
    allowed,out = at(rules,"close",**args)
    prove("OneOfThemWorks all attempted closures and fallbacks",
          z.And(required,mkt),z.And(allowed,out["closed"]>=n,out["closed"]<=n+1))


def terminal(rules,tag):
    side,units,index,unpaid,mm,im,lock,gone = z.Ints("side units index unpaid mm im lock gone")
    row = post(rules,"row")
    bounds = z.And(words(units,index,unpaid,mm,im,lock),fits(side,1),
                   mm<=CAP,im<=CAP,lock<=mm,0<=gone,gone<=int(tag==12))
    obligation(rules,"row",bounds,row["mm"]<=CAP,row["im"]<=CAP,row["lock"]<=CAP,
               suffix=str(tag))
    # Initially SumsExact gives lock=0 for an empty slot. For a live
    # slot its lock may be arbitrarily large. But the permutation writes
    # each such slot once, and every replacement obeys the three bounds.
    active,original,replacement = z.Ints("active original replacement")
    column = z.If(active!=0,replacement,original)
    prove("OneOfThemWorks physical column "+str(tag),z.And(
        fits(active,1),words(original,replacement),replacement<=CAP,
        z.Implies(active==0,original==0)),column<=CAP)
    columns = [x for at in (208,216,224) for x in z.IntVector("column_"+str(at),8)]
    totals = post(rules,"totals")
    obligation(rules,"totals",
        z.And(words(v("spare"),*columns),fits(v("old_bankrupt"),4),*(x<=CAP for x in columns)),
        totals["locked"]==z.Sum(columns[16:]),totals["mm"]==z.Sum(columns[:8]),
        totals["im"]==z.Sum(columns[8:16]),suffix=str(tag))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["compiler"]==CURRENT_COMPILER and build["reference"]==UPSTREAM,
            "wrong portfolio witness project")
    chain = Builder(project)
    both,certificates,digests = {},{},{}
    common = None
    for tag,(name,pin) in call.PINS.items():
        key = str(tag)
        row,item = inventory[key],history["selectors"][key]
        raw = (project/name).read_bytes()
        digest = sha256(raw).hexdigest()
        require(tag in build["generated"] and row["generated"] and row["output"]==name and
                digest==pin==row["source_sha256"]==build["bindings"][key]["source"]==
                item["source_sha256"] and not item["external_calls"] and not item["closed"],
                "unbound witness "+key)
        digests[key] = digest
        source = raw.decode("ascii")
        guards,tail = walk.parse(source,tag,count_closes=(tag==12))
        lines = [""]+[s.strip().replace("look_","") for s in source.splitlines()]
        start = 685 if tag==10 else 681
        require(lines[47:627]==lines[start:start+580],"different second settlement")
        if common is None:
            common = lines[47:655]
            call.lookup(chain)
            call.booking(chain,lines)
            call.margins(chain,lines)
            call.first_visit(chain,lines)
        else:
            require(lines[47:655]==common,"witnesses settle differently")
        call.entry(chain,tag)
        call.gate(chain,tag,guards)
        call.second_visit(chain,tag,lines)
        if tag==12:
            call.close_visit(chain,lines)
            wide_moves(lines)
            wide_limits(lines)
        call.row_effect(chain,tag,lines)
        call.reduction(chain,tag,tail)
        # Recheck the handoffs and the conditional guard comparison for
        # these very rule objects before strengthening their hypotheses.
        certificates[key] = chain.compose(tag)
        both[tag] = dict(chain.rules)
    projection()
    settlement(both[10])
    first_handoff(both[10])
    for tag,rules in both.items():
        headers(rules,tag)
        terminal(rules,tag)
    choice = decision(project,both)
    second(project,both[10],10)
    debt = second(project,both[12],12)
    closing(both[12])
    return dict(targets=["PortfolioText.OneOfThemWorks"],scope=__doc__,
        selectors=[10,12],source_sha256=digests,reference=UPSTREAM,
        composition=certificates,contracts=[choice,debt],
        assumptions=["Positions.Sane, VaultCovers and tokens < most on decoded accounts",
                     "DexOf, PortfolioOf, writable portfolio and ordered permutation of writable markets",
                     "single-byte instruction, stable clock, account identity, typed source semantics",
                     "exact integer products and Euclidean division at the named wide arithmetic cuts"],
        refresh="no Broke position",close="some Broke, each in wind-down or active and Young",
        history_proved=False,formal_equivalence=False)
