"""TakeoverText.Works, selector 15. Sufficient admission at generated scalar
boundaries on the Sane, VaultCovers, Distinct, Allowed, TakerIsReady and
activeLegs < 2^63 domain. No assumption of success, payment, margin credit,
available fee, or an unchanged denominator after splitting units.

Use the decoded records, clock and wire from the offer traversal, the unique
nonzero word, and its two distinct slots. Use structural source bindings
and mathematical cuts at widened quotients. The product and
rounding lemmas are composed by hand with the bounded scalar blocks. The
argument relies on the reviewed translation of Lean's query definitions
(smallestPiece / enoughFor in particular), ABI, row lookup, traversal,
memory and sequential source semantics. No mechanized Lean refinement,
compiler or ELF theorem, nor a universal model of history.
"""
from hashlib import sha256
import re

import z3 as z

from backing_invariants import MAX, WIDE, least, prove, require, words
from current_trading import observe
import current_takeover as split
from source_offer import PINS, shape
from source_walk_close import Fragment

Z = z.IntVal(0)
ONE = z.IntVal(1)
UNIT = 2**16
CAP = 2**57
VALUE = 10**17
OI = 10**13
RAW = 10**16


def ok(f):
    return z.And(f.ok, *f.flags)


def excess(a, b):
    return z.If(a > b, a - b, 0)


def high(a, b):
    return z.If(a > b, a, b)


def checked_quotients(lines):
    # q = floor(n/d) fits iff n < 2^64*d. Saturating shares
    # test the high limb before every potentially overflowing division.
    n, d, hi, q = z.Reals("num den hi quotient")
    radix = MAX + 1
    prove("15 high limb implies safe checked quotient",
          z.And(0 <= n, n <= MAX**2, hi >= 0, hi*radix <= n,
                n < (hi+1)*radix, d >= hi+1, q >= 0, q*d <= n),
          z.And(hi <= MAX, d > 0, q < radix), "QF_NRA")
    for at, x, y, den in (
            (714, "read_23", "calc154", "read_11"),
            (1111, "read_16", "10000", "read_15"),
            (1145, "calc73", "1000000", "read_13"),
            (1207, "calc91", "10000", "calc94"),
            (1241, "calc107", "1000000", "read_13"),
            (1301, "calc128", "10000", "calc94"),
            (1335, "calc141", "1000000", "read_13"),
            (3470, "calc651", "calc740", "calc362")):
        product = f"u128({x}) * u128({y})"
        top, result, wide = (lines[at+i].split()[1].split(":")[0] for i in (0, 1, 6))
        require(lines[at] == f"let {top}:u64 = u64({product} / {radix})"
                and lines[at+2:at+8] == [
                    f"if {den} <= {top}", f"{result} = {MAX}", "else",
                    f"require {den} != 0 else 34",
                    f"let {wide}:u128 = {product} / u128({den})",
                    f"require {wide} <= u128({MAX}) else 34"],
                "15 checked share " + str(at))
    a, b, t, s = z.Reals("a b rate step")
    prove("15 ordered products fit even with ceil adjustment",
          z.And(words(a, b, t, s), a <= b, t <= s),
          z.And(0 <= a*t, a*t <= b*s, b*s + MAX <= WIDE), "QF_NRA")
    prove("15 basis points including the fronting limit",
          z.And(words(a, t), t <= 10000), a*t <= a*10000, "QF_NRA")
    # Includes nominal fee, OI, per-leg notional and both zero-rate fees.
    prove("15 mark times a piece is within market notional",
          z.And(words(a, b, t), a <= b, b*t <= VALUE*10**6),
          a*t <= VALUE*10**6, "QF_NRA")
    value, product, rate = z.Ints("value product rate")
    prove("15 rounded notional and rate fit",
          z.And(0 <= product, product <= VALUE*10**6, 0 <= value, value <= VALUE,
                0 <= rate, rate <= value*10000),
          z.And((product+999999)/10**6 <= VALUE, (rate+9999)/10000 <= value))


def front(lines):
    # Three uses of the same ceiling. Use a single symbolic product at
    # this cut, so payable during the scan and at the fill coincide.
    for at, dst, basis, rate in ((549,105,104,97),(2045,346,345,1),(3432,728,727,1)):
        require(lines[at] == f"let calc{dst}:u128 = u128(calc{basis}) * u128(calc{rate}) / u128(10000)",
                "15 front cap")
    cash, fund, lent, product = z.Ints("pool insurance lent front_product")
    limit = product / 10000
    available = cash + least(fund, excess(limit, lent))
    bounds = z.And(words(cash, fund, lent), cash + fund <= MAX, 0 <= product,
                   product <= least(fund+lent, MAX)*10000)
    for lo, hi, x, y, basis in ((531,549,"read_10","read_12",104),
                                (2027,2045,337,340,345),(3414,3432,361,365,727)):
        f = Fragment(lines[lo:hi], {x:fund, y:lent})
        prove("15 same lending base "+str(lo), bounds,
              z.And(ok(f), f[basis] == least(fund+lent, MAX), words(limit)))
    g, h, owed, active = z.Ints("gainL gainT owed active")
    def payable(gain):
        return z.If(active == 0, 0, z.If(owed <= available, gain, excess(cash, owed-gain)))
    # A missing row has gain zero, which always passes as funds >= cash.
    domain = z.And(bounds, words(g, h, owed), g+h <= owed, z.Or(active == 0, active == 1),
                   payable(g) == 0, payable(h) == 0)
    scan = Fragment(lines[550:653], {105:limit, "read_9":cash, "read_10":fund,
                    "read_12":lent, "read_11":owed, "read_23":h, "read_30":g, 100:active})
    prove("15 UpToDate payable at both visits", domain,
          z.And(ok(scan), scan[112] == available))
    # Ready taker brings zero gain, so settling at the unchanged index
    # cannot release even part of either gain.
    net = z.Int("net_lock")
    for long in (True, False):
        p = Fragment(lines[2046:2148] + lines[3433:3455],
               {346:limit, 728:limit, 337:fund, 339:cash, 340:lent, 325:owed, 341:g,
                4:ONE, 281:Z if long else g, 333:g if long else Z, 280:Z if long else net, 332:net if long else Z})
        prove("15 no payment and unchanged funds "+str(long), z.And(domain, active == 1, h == 0, words(net)),
              z.And(ok(p), p[353] == available, p[357] == 0, p[370] == (0 if long else net), p[371] == (net if long else 0),
                    p[361] == fund, p[362] == owed, p[364] == cash, p[365] == lent,
                    p[735] == available, p[372] == (0 if long else g),
                    p[373] == (g if long else 0)))


def scan(project, lines):
    n, before, gain, active, price, now, last, age, l, s = z.Ints(
        "visited prior_sum gain active mark now last age long short")
    young = z.And(price != 0, excess(now,last) <= age)
    held = z.If(l == 0, s, l)
    pre = z.And(words(gain, price, now, last, age, l, s), 0 <= n, n < 16,
                before >= 0, z.Or(active == 0, active == 1),
                z.Implies(z.And(active == 1, held != 0), young))
    f = Fragment(lines[653:699] + lines[751:781],
            {100:active, "read_13":price, "read_18":last, "read_19":age,
             "read_30":gain, "arg1":now, "arg2":least(before, MAX), "arg4":n*UNIT,
             "fn0_calc5":l, "fn0_calc8":s})
    total = before + z.If(z.And(active == 1, young), gain, 0)
    prove("15 Priced and full gains by prefix", pre, z.And(
        ok(f), f[149] == least(total, MAX), f[178] == (n+1)*UNIT))
    require(lines[35] == "var st_gains:u64 = 0" and lines[38] == "var st_flags:u64 = 0"
            and lines[781:784] == ["st_gains = calc149","st_other = calc166","st_flags = calc178"]
            and lines[3582] == "let carry_flags:u64 = calc757"
            and lines[3621] == "st_flags = carry_flags"
            and lines[3636] == "var finishstate11:u64 = st_flags", "15 prefix binding")
    return observe(project, "takeover_path_flags", 2,
        dict(active=active, mark=price, slot=now, updated=last, age=age, held=held, gain=gain),
        dict(flags=n*UNIT, gains=least(before, MAX)), dict(flags=f[178], gains=f[149]),
        pre, "TakeoverText.Works scan")


def request(project, lines):
    n, mark, last, age, now, raw = z.Ints("count mark last age now raw")
    free, locked, total, mm, lock, gain, gains = z.Ints(
        "loser_free loser_locked loser_mm mm lock gain gains")
    prefix = z.And(1 <= n,n <= 16, words(mark,last,age,now,raw,free,locked,total,mm,lock,gain),
                   0 < raw, mark > 0, mark <= 10**12, excess(now,last) <= age,
                   gains >= 0, lock <= locked, free + locked <= MAX, lock < mm, mm <= CAP,
                   z.Or(free == 0, lock == mm),
                   z.Or(free+locked+gains < total, free+lock+gain < mm*3/5))
    for long in (True, False):
        a = Fragment(lines[930:934] + lines[954:1078],
            {3:Z, "st_flags":n*UNIT, "st_slot":now, "read_13":mark,
             "read_25":last, "read_26":age, "st_capL":free, "st_lockL":locked,
             "read_41":lock, "read_38":gain, "read_39":mm, "st_mmL":total,
             "st_gains":least(gains, MAX), "fn0_calc5":Z, "fn0_calc8":Z,
             "fn1_calc5":raw if long else Z, "fn1_calc8":Z if long else raw})
        prove("15 CanBeTaken after saturation "+str(long), prefix,
              z.And(ok(a), free == 0, a[52] == int(long)))
    u, v, rate, fee, plain = z.Ints("min_piece round_piece rate fee plain")
    b = Fragment(lines[1179:1207] + lines[1275:1301],
                 {56:plain, "read_13":mark, "read_15":rate, "read_27":fee,
                  86:u,120:v, "read_39":mm, "read_41":lock})
    prove("15 smallest positive and lack plus rounding fits",
          z.And(prefix, words(u,v,rate,fee), fee <= rate, rate <= 10000,
                z.Or(plain==0,plain==1)),
          z.And(ok(b), b[126] >= 1, b[94] == rate-fee, b[128] == mm-lock+b[90]))
    held, asked, small, enough = z.Ints("held asked smallest enough")
    amount = high(small, enough)
    needed = z.If(excess(held,amount) <= small, held, amount)
    qty = least(needed,asked)
    allowed = z.And(words(held,asked,small,enough), held > 0, small > 0, asked > 0,
                  z.Or(qty == needed, z.And(small <= qty, small <= (held-qty)/2)),
                  1 <= n, n <= 16)
    p = Fragment(lines[1369:1421] + lines[3517:3523],
                 {59:held, "leg_value":asked, 126:small, 154:enough, "st_flags":n*UNIT})
    end = Fragment([s.replace("finishcalc","calc") for s in lines[3727:3739]],
                   {"finishstate11":p[757], "input_len":1+8*n})
    prove("15 Allowed and exactly one hit", allowed, z.And(
        ok(p), p[163] == qty, qty > 0, qty <= held, p[757] == n*UNIT+1, ok(end)))
    return observe(project, "takeover_path_piece", 3,
          dict(asked=asked,held=held,smallest=small,enough=enough),
          dict(flags=n*UNIT), dict(flags=p[757],quantity=p[163]),
          allowed, "TakeoverText.Works nonzero hit and exact wire")


def rounding():
    # For a positive denominator, floor here can only exceed any integer
    # lower bound, and ceil is below any integer upper bound. The one-word
    # gap is the negation over integers, lifted to the reals for nlsat.
    n, d, lo, hi = z.Reals("numerator denominator lo hi")
    prove("15 floor and ceil obey integer envelopes",
          z.And(d > 0, lo*d <= n, n <= hi*d),
          z.And(n < (hi+1)*d, (lo-1)*d < n), "QF_NRA")
    b, o, x, q, h = z.Reals("basis oi raw qty held")
    prove("15 positive held implies a live side and bounded opening",
          z.And(0 < x, x <= b, 0 <= o, o <= b, 0 < q, q <= h, h*b <= x*o),
          z.And(o > 0, h <= o, q*o <= q*b, q*b <= x*o), "QF_NRA")
    # floor(q*b/o) <= ceil(q*b/o) <= x. On full close remove
    # x instead of ceil. Both cases feed the same updated denominator.
    a, g = z.Reals("added gone")
    post = b-g+a
    parts = z.And(0 < a, a <= g, g <= x, x <= b)
    prove("15 changed denominator does not increase either fraction",
          parts, z.And(a <= post, x-g <= post, post <= b,
                       a*b <= x*post, (x-g)*b <= x*post), "QF_NRA")
    y, new, cap = z.Reals("units new_basis old_contracts_up")
    prove("15 old upper contract count still bounds both pieces",
          z.And(b > 0, new > 0, o >= 0, x >= 0, y >= 0,
                y*b <= x*new, x*o <= cap*b),
          y*o <= cap*new, "QF_NRA")
    # Covers also the generated shortcut new <= oi. The other side can
    # be chosen on an empty row, whose margin is unconditionally zero.
    prove("15 fewer units per contract shortcut", z.And(
        0 < new, new <= o, y >= 0, y*o <= cap*new), y <= cap, "QF_NRA")


def side(lines):
    # Connect split.movement / split.rates to checked OI and unit writes.
    # Substitute at the four widened divisions only. Their bounds follow
    # from rounding(), including the empty opposite side.
    o, b, other, raw, added, gone, h, qty, live = z.Ints(
        "oi basis other raw added gone held qty live")
    domain = z.And(words(o,b,other,raw,added,gone,h,qty,live),
        0 < qty, qty <= h, h <= o, o <= OI, o <= b, o <= other, b <= RAW, other <= RAW,
        0 < added, added <= gone, gone <= raw, raw <= b,
        z.Implies(qty==h,gone==raw), z.Implies(b==o,z.And(added==qty,raw==h,gone==qty)),
        1 <= live, live < 2**63)
    for long in (True, False):
        L, S = (b,other) if long else (other,b)
        env = {163:qty, "read_1":o,"read_2":L,"read_4":o,"read_5":S,
               "read_10":live, 187:Z, 188:Z if long else raw,
               194:raw if long else Z, 195:Z, 235:Z if long else raw,
               236:raw if long else Z, "downL":h if long else Z, "downS":Z if long else h,
               "openL":added if long else Z, "openS":Z if long else added,
               "closeL":gone if long else Z, "closeS":Z if long else gone}
        amounts = {1552:"downS",1562:"downL",2194:"openL",2204:"closeL",
                   2264:"openS",2274:"closeS"}
        body = [lines[i].split(" = ")[0]+" = u128("+amounts[i]+")"
                if i in amounts else lines[i]
                for i in [*range(1547,1618),*range(2148,2296),*range(2704,2788)]]
        a = Fragment(body,env)
        remainder = raw-gone
        prove("15 both checked sides and leg count "+str(long), domain,
              z.And(ok(a), a[213]==0, a[218]==qty, a[219]==0, a[392]==o, a[412]==o,
                    a[394]==(b-gone+added if long else other),
                    a[414]==(other if long else b-gone+added),
                    a[544]==(added if long else remainder),
                    a[549]==(remainder if long else added),
                    a[553]==live+z.If(remainder!=0,1,0)))


def values(lines):
    # Widening, basis-point and notional limits are checked above. Bind
    # each ceiling used to obtain the ordered terms at the margin cut.
    # Gross is the *product*, as are the two rates, before rounding.
    gross, maint, init = z.Ints("gross maint init")
    domain = z.And(0<=gross, gross<=VALUE*10**6, 0<=maint, maint<=init,
                   init<=((gross+999999)/1000000)*10000)
    for at, im, k in ((256,308,13),(420,472,61),(2830,2878,563),(2974,3022,603)):
        body = lines[at:at+6]+lines[im:im+3]
        for offset, x, read, cut in ((0,k,13,"gross"),(3,k+2,15,"maint"),(6,k+2,14,"init")):
            product = f"u128(calc{x}) * u128(read_{read})"
            require(body[offset].count(product)==1,"15 margin operands "+str(at))
            body[offset] = body[offset].replace(product,f"u128({cut})")
        p = Fragment(body,dict(gross=gross,maint=maint,init=init))
        m, i = p[k+4],p[k+(18 if at<500 else 17)]
        prove("15 price then ordered margin rates "+str(at),domain,z.And(
              ok(p), p[k+2]==(gross+999999)/1000000, m==(maint+9999)/10000,
              i==(init+9999)/10000, m<=i, i<=VALUE))
    # Exactly the same conversion round-up for both scan roles and both
    # fills. A zero denominator is unreachable on the division branch.
    raw, oi, basis, upper = z.Ints("raw oi basis upper")
    for at, k, arg in ((242,10,9),(406,58,57),(2816,560,544),(2960,600,549)):
        body = lines[at:at+14]
        # In these blocks only the scan uses registers two apart.
        interest = k-4 if at<500 else k-2
        units = k-2 if at<500 else k-1
        product = f"(u128(calc{arg}) * u128(calc{interest}) + u128(calc{units} - 1)) / u128(calc{units})"
        require(body[9].endswith(" = "+product),"15 position conversion")
        body[9] = body[9].replace(product,"u128(upper)")
        p = Fragment(body,{arg:raw,interest:oi,units:basis,"upper":upper})
        prove("15 checked contract conversion "+str(at),
              z.And(words(oi,basis,raw,upper),raw<=basis,oi<=OI,upper<=oi),
              z.And(ok(p),p[k+3]==z.If(basis<=oi,raw,upper),p[k+3]<=oi))


def held_and_fee(lines):
    o,b,x,h,g,q,product,rate,lock,share = z.Ints(
        "oi basis raw held removed qty price_product fee_product lock share")
    domain = z.And(words(o,b,x,h,g,q,lock,share), 0<q,q<=h,h<=o,o<=b,
        0<g,g<=x,x<=b,z.Implies(q==h,g==x),z.Implies(o==b,h==x),share<=lock,
        0<=product,product<=VALUE*10**6,0<=rate,rate<=(product/1000000)*10000)
    for long in (True,False):
        vals = {1105:"down",1432:"removed",1438:"share"}
        body = [lines[i].split(" = ")[0]+" = u128("+vals[i]+")"
                if i in vals else lines[i] for i in [*range(1074,1111),*range(1421,1453)]]
        body = [s.replace("u128(calc163) * u128(read_13)","u128(price_product)")
                .replace("u128(calc173) * u128(read_27)","u128(fee_product)") for s in body]
        other = z.Int("other_side_units")
        f = Fragment(body,{"fn1_calc5":x if long else Z,"fn1_calc8":Z if long else x,
            "read_1":o, "read_2":b if long else other,"read_4":o,"read_5":other if long else b,
            163:q, "read_41":lock,"down":h,"removed":g,"share":share,
            "price_product":product,"fee_product":rate})
        prove("15 held, gone and proportional debit "+str(long),z.And(domain,words(other)),
              z.And(ok(f), f[59]==h,f[55]==x,f[53]==o,f[54]==b,f[179]==g,
                    f[183]==least(rate/10000,share),f[183]<=lock,f[184]==lock-f[183]))


def margins(lines):
    # The two rounded percentage terms are ordered by mmBps <= imBps.
    # Their monotonicity follows by applying checked_quotients and rounding
    # twice (mark then rate). The cushion uses the *new* side comparison.
    # Discharge the exact generated additions, floors and minimums.
    u, v, cut, new_cut, m, i, a, b, minimum, empty = z.Ints(
        "before_contracts after_contracts cut new_cut m i a b minimum empty")
    domain = z.And(words(u,v,m,i,a,b,minimum), v <= u, u <= OI, a <= m, b <= i,
                   m <= i, a <= b, i <= VALUE, minimum <= VALUE, 0 < minimum,
                   z.Or(cut==0,cut==1), z.Or(new_cut==0,new_cut==1),
                   z.Or(empty==0,empty==1), z.Implies(empty==0,new_cut <= cut))
    def margin(c, flag, term):
        return high(minimum, term + z.If(flag==1,(c+1999999)/2000000,0))
    old_mm, old_im = margin(u,cut,m), margin(u,cut,i)
    for at, offset, flat in ((2836,0,545),(2980,40,550)):
        p = Fragment(lines[at:at+42]+lines[at+45:at+78],
            {560+offset:1-new_cut,563+offset:v,567+offset:a,580+offset:b,
             flat:empty, "read_16":minimum})
        mm, im = p[578+offset], p[588+offset]
        prove("15 both margins below old cached margins "+str(at), domain,
              z.And(ok(p), mm == z.If(empty==1,0,margin(v,new_cut,a)),
                    im == z.If(empty==1,0,margin(v,new_cut,b)),
                    mm <= im, mm <= old_mm, im <= old_im, old_mm <= old_im, old_im <= CAP))
    raw, index, entry, lock, free = z.Ints("raw index entry lock free")
    for role, start in enumerate((262,426)):
        offset = 48*role
        # This time the row can also be absent, or a flat unpaid gain.
        mm, im = z.If(raw==0,0,old_mm), z.If(raw==0,0,old_im)
        env = {9+offset:raw,4+offset:index,10+offset:1-cut,13+offset:u,
               17+offset:m,31+offset:i, "read_16":minimum,
               f"read_{22+7*role}":entry, f"read_{24+7*role}":mm,
               f"read_{25+7*role}":im, f"read_{26+7*role}":lock, f"read_{role}":free}
        p = Fragment(lines[start:start+46] + lines[start+49:start+98],env)
        sane = z.And(domain, words(raw,index,entry,lock,free),
                     z.Or(raw==0,index==entry), lock<=mm, z.Or(free==0,lock==mm))
        prove("15 Settled, lock bounds and full when free "+str(role), sane,
              z.And(ok(p), mm <= im, im <= CAP))


def settlement(lines):
    # No-position taker and loser at current index. Every PnL
    # multiplication has one zero factor even on the unused side.
    K, J, gain, lock, owed, pool, fund, lent, raw = z.Ints(
        "kLong kShort gain net_lock owed pool insurance lent raw")
    mm, im = z.Ints("mm im")
    pre = z.And(words(K,J,gain,lock,owed,pool,fund,lent,raw,mm,im), raw>0, gain<=owed)
    for long in (True,False):
        left, right = (Z,raw) if long else (raw,Z)
        maps = Fragment(lines[1453:1547], {
            52:z.IntVal(int(long)),184:lock, "fn0_calc5":Z,"fn0_calc8":Z,
            "fn1_calc5":right,"fn1_calc8":left, "read_30":Z,"read_31":Z,"read_32":Z,
            "read_33":Z,"read_34":Z,"read_37":K if long else J,"read_38":gain,
            "read_39":mm,"read_40":im})
        fields = {k: maps[k] for k in (187,188,189,190,193,194,195,196,197,200)}
        # Specialize the branch on raw!=0 before interpreting the index
        # so that zero factors simplify syntactically, without assuming
        # the values of c232 or c234.
        indices = Fragment(lines[1643:1667],{**fields,"read_0":K,"read_3":J})
        prove("15 entry and directional wiring "+str(long), pre,
              z.And(ok(maps),ok(indices),indices[232]==J, indices[234]==(K if long else J),
                    indices[235]==left, indices[236]==right))
        p = Fragment(lines[1667:2027], {
            **fields,232:J,234:K if long else J,235:left,236:right,
            "read_6":pool,"read_7":fund,"read_8":owed,"read_9":lent})
        prove("15 no new gain, debt or lock seizure "+str(long), pre,
            z.And(ok(p),p[282]==0,p[334]==0,p[341]==gain,p[325]==owed,
                  p[337]==fund,p[339]==pool,p[340]==lent,
                  p[281]==(0 if long else gain),p[333]==(gain if long else 0),
                  p[280]==maps[193],p[332]==maps[200]))


def trading(lines):
    # Neither side opens net OI. This bypasses the market's *current*
    # maxOi even where it is below old OI. Both trade fees are zero.
    q, oi, cap, product, move, nominal, reward = z.Ints(
        "qty oi market_limit marked_quantity move nominal reward")
    pre = z.And(words(q,oi,cap,nominal,reward), 0 < q, q <= oi, oi <= OI,
                0 <= product, product <= VALUE*10**6, 0 <= move, move <= 10**16)
    # move is mark * (imBps - mmBps), product is OI * mark.
    a = Fragment([lines[1624].split(" = ")[0]+" = u128(move_product) / u128(10000)",
                  *lines[1625:1643],*lines[2296:2302],
                  lines[2302].replace("u128(calc417) * u128(read_13)", "u128(marked)"),
                  *lines[2303:2321]],
                 {213:Z,163:q,219:Z,4:ONE,392:oi,412:oi,"read_19":cap,
                  "move_product":move,"marked":product})
    prove("15 no net opening",pre,z.And(ok(a),a[224]==1,a[228]==1,a[417]==oi))
    for long in (True,False):
        f = Fragment([*lines[2412:2427],
                      lines[2427].split(" = ")[0]+" = u128(notional)",
                      *lines[2428:2445],lines[2445].split(" = ")[0]+" = u128(notional)",
                      *lines[2446:2459]],
                     {163:q,377:z.IntVal(int(long)),374:z.IntVal(int(not long)),
                      218:q,219:Z,"notional":nominal,"read_11":reward})
        prove("15 no spread or trading charge "+str(long),pre,
              z.And(ok(f), f[450]<=q, f[456]<=q, f[448]==0, f[461]==0,
                    f[462]==0, f[464]==reward))


def carry(project, lines):
    # Readiness: noPosition replaces an all-zero row. Existing locks equal
    # existing maintenance. The old loser's IM already fits before fees.
    free, locked, initial, lost, ml, il, lock, mm, im, nominal, share, t, i, l, j, credit = z.Ints(
        "free locked initial lost mmL imL lock mm im nominal share newMm newIm leftMm leftIm credit")
    # SumsExact and UpToDate bound the seven remaining rows of
    # each portfolio. margins() bounds both replacements separately.
    parts = z.IntVector("margin_part",7)
    prove("15 SumsExact room for one replacement",
          z.And(*(z.And(0<=v,v<=CAP) for v in parts),0<=mm,mm<=CAP),
          z.And(z.Sum(parts)+mm<=8*CAP,8*CAP<MAX))
    pre = z.And(words(free,locked,initial,lost,ml,il,lock,mm,im,nominal,share,t,i,l,j,credit),
        locked<=7*CAP, initial<=7*CAP, ml-mm<=7*CAP, il-im<=7*CAP,
        l<=mm, t<=mm,
        lock<mm, mm<=im, im<=CAP, lock<=lost, mm<=ml, im<=il, share<=lock,
        locked<=initial, initial+im<=free+locked, free+locked+lost<=MAX,
        t<=i, i<=im, l<=j, j<=im)
    # Include the fee cap, post-settlement clipping and both mappings of
    # debt, releases, fees and payments into the same generated suffix.
    fee = least(nominal,share)
    first, second = z.Ints("first second")
    pre = z.And(pre, words(first,second))
    results = []
    for long in (True,False):
        side = z.IntVal(int(long))
        debit = Fragment(lines[1441:1453]+lines[1499:1505]+lines[1541:1547],
                         {186:side,175:nominal,181:share,"read_41":lock,"read_34":Z})
        before = {183:debit[183], 186:side, 193:debit[193], 200:debit[200],
                  370:debit[193],371:debit[200],578:t if long else l,588:i if long else j,
                  618:l if long else t,628:j if long else i,282:Z,334:Z,448:Z,461:Z,462:Z,
                  663:first,678:second,750:credit, "read_32":Z,"read_33":Z,"read_34":Z,
                  "read_39":mm,"read_40":im,"read_41":lock,"st_capL":Z,
                  "st_lockL":lost,"st_mmL":ml,"st_imL":il,
                  "st_capT":free,"st_lockT":locked,"st_mmT":locked,"st_imT":initial}
        p = Fragment(lines[2914:2932]+lines[3058:3076]+lines[3136:3178]+
                     lines[3213:3255]+lines[3262:3414]+lines[3501:3517],before)
        prove("15 TakerIsReady implies every cash and IM guard "+str(long),pre,z.And(
            ok(debit), ok(p), p[654]==0, p[670]==least(l,lock-fee),
            p[715]+p[717]+fee==lock, p[717]<=l, p[716]==lost-lock+p[717],
            p[721]==free+fee-t, p[722]==locked+t, p[723]==t, p[701]==initial+i,
            p[755]==0))
        results.append((p[721],p[722],p[701]))
    direction = z.Bool("take_long")
    after = [z.If(direction,x,y) for x,y in zip(*results)]
    return observe(project,"takeover_path_carry",3,
        dict(originalIm=im,newMm=t,newIm=i,fee=fee),
        dict(free=free,locked=locked,initial=initial),
        dict(zip(("free","locked","initial"),after,strict=True)),
        pre,"TakeoverText.Works readiness without credit")


def finish(lines):
    # The unique hit writes one touched digit per portfolio. Clearing a
    # row only replaces well-sized fields by zero. Every other position
    # and the two inserted ones have lock <= mm <= im <= 2^57.
    pos, count, total, value = z.Ints("pos count total value")
    prove("15 touched digit and tail",z.And(pos>=0,pos<8),
          z.And((pos+1)%16<=8,(pos+1)/16==0,pos*96<=672,(pos*96)%96==0))
    for role in (0,1):
        for k in range(3):
            at = 3704 + 14*role + 3*k
            p = Fragment([s.replace(f"finish{role}sum{k}","calc1")
                          for s in lines[at:at+2]],
                         {1:total,f"finish{role}part{k}":value})
            prove(f"15 rescan portfolio {role} column {k}",
                  z.And(0<=count,count<8,0<=total,total<=count*CAP,0<=value,value<=CAP),
                  z.And(ok(p),p[1]==total+value,p[1]<=(count+1)*CAP))


def verify(project, history):
    module, pin = PINS[15]
    raw = (project/(module.lower()+".root")).read_bytes()
    require(sha256(raw).hexdigest()==pin==history["selectors"]["15"]["source_sha256"],
            "15 Works source binding")
    source = raw.decode("ascii")
    shape(15,source)
    lines = [re.sub(r" else \d+$"," else 34",s.strip()).replace("step_","")
             .replace("fn2_calc","calc") for s in source.splitlines()]
    split.rates(lines)
    split.movement(lines)
    checked_quotients(lines)
    front(lines)
    flags = scan(project,lines)
    piece = request(project,lines)
    rounding()
    held_and_fee(lines)
    side(lines)
    values(lines)
    margins(lines)
    settlement(lines)
    trading(lines)
    money = carry(project,lines)
    finish(lines)
    return dict(selector=15,source_sha256=pin,targets=["TakeoverText.Works"],
                contracts=[flags,piece,money],scope=__doc__,formal_equivalence=False)
