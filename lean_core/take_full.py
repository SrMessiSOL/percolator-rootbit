"""TakeoverText.Works, economic implications between the typed registers.

Prove the guards under their own paths. Check each substitution against
the actual operands of the same visit. For variable divisors use exact
multiplication and rounding cuts, keeping the branch predicate and
result guard. The external inputs are the decoded ledger and lookup
projections and the mathematical quotient lemmas proved together with
current_takeover_admission. No assertion of whole-program equivalence.
"""
from hashlib import sha256

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_offer_state import Edges, same
from current_takeover_path import CAP, OI, RAW, VALUE, excess, high
from source_offer import PINS
from take_join import Cut, Proofs, register


Z = z.IntVal
ZERO, ONE = Z(0), Z(1)
RADIX = MAX+1


class Visit:
    def __init__(self, e, proofs, row, scan):
        self.e, self.proofs, self.row, self.scan = e, proofs, row, scan
        self.gate = e.one("let", "arg0" if scan else "step_tail_0", row).path
        self.memo = {}
        self.checked = set()

    def node(self, name):
        if isinstance(name, z.ExprRef):
            return name
        if name in self.memo:
            return self.memo[name]
        if isinstance(name, int) and not self.scan:
            term = register(self.e, self.row, name)
        else:
            key = "fn2_calc"+str(name) if isinstance(name, int) else name
            key = key if self.scan else "step_"+key
            if self.e.get("let", key, self.row):
                term = self.e.one("let", key, self.row).value
            else:
                start = self.e.one("var", key, self.row)
                updates = self.e.get("set", key, self.row)
                require(len(updates) in (1, 2), ("15 branch arity", key))
                test = updates[0].path
                alternative = updates[1].value if len(updates) == 2 else start.value
                term = z.If(test.arg(test.num_args()-1), updates[0].value, alternative)
                self.e.merged(start.value, [(w.path, w.value) for w in updates],
                              term, key, start.path)
        self.memo[name] = term
        return term

    def guard(self, line):
        self.checked.add(line)
        return self.e.guards[line, self.row]

    def lines(self, a, b):
        return sorted(k for k, row in self.e.guards if row == self.row and a <= k <= b)

    def block(self, label, inputs, sites, outputs, pre, claim=lambda *_: True):
        c = Cut((label, self.row))
        c.bind(self.gate, z.BoolVal(True))
        for name, value in inputs.items():
            c.bind(self.node(name), value)
        guards = []
        for line in sites:
            g = self.guard(line)
            guards.append(z.Implies(c.read(g.path), c.read(g.value)))
        values = [c.read(self.node(name)) for name in outputs]
        # Simplify only the projected scalar slice. This eliminates
        # zero factors in the two PnL calculations before QF_LIA.
        self.proofs.check(label, pre, z.simplify(z.And(*guards, claim(*values))))

    def ratio(self, dest, a, b, d, up=False):
        x, y, den = (self.node(k) for k in (a, b, d))
        p = x*y
        value = self.node(dest)
        require(z.is_app_of(value, z.Z3_OP_IDIV), ("15 quotient", dest))
        same(value.arg(1), den, "15 quotient denominator "+str(dest))
        if up:
            total = value.arg(0)
            require(z.is_add(total) and total.num_args() == 2, ("15 adjusted numerator", dest))
            same(total.arg(0), p, "15 ceiling product "+str(dest))
            adjust = total.arg(1)
            if z.is_int_value(den):
                same(z.simplify(adjust), Z(den.as_long()-1), "15 constant ceiling adjustment")
            else:
                same(adjust, den-Z(1), "15 variable ceiling adjustment")
        else:
            same(value.arg(0), p, "15 floor product "+str(dest))
        return p


def rd(k):
    return "read_"+str(k)


def division_laws():
    # A Euclidean quotient supplies q*d <= p < (q+1)*d when d>0.
    # On the executed branch d>floor(p/R), hence p<R*d and q<R.
    p, q, d = z.Reals("numerator quotient divisor")
    prove("15 high limb entails a Word quotient", z.And(
        0 <= p, p < RADIX*d, q >= 0, q*d <= p), z.And(d > 0, q < RADIX), "QF_NRA")
    a, b, r = z.Reals("piece bound rate")
    prove("15 nonnegative bounded product cut", z.And(words(a, b, r), a <= b),
          z.And(0 <= a*r, a*r <= b*r, b*r <= MAX**2), "QF_NRA")
    a, b, d = z.Ints("smaller larger divisor")
    for k in (10000, 1000000):
        prove("15 ordered rounded products "+str(k),
              z.And(0 <= a, a <= b, b <= k*VALUE),
              z.And((a+k-1)/k <= (b+k-1)/k, (b+k-1)/k <= VALUE))


def saturating(v):
    # Exact numerator and denominator identity across the high limb,
    # lazy division, guard and low-limb rounding. Includes zero divisors.
    sites = [(715, 155, 157, rd(23), 154, rd(11))] if v.scan else [
        (1112, 61, 63, rd(16), Z(10000), rd(15)),
        (1146, 74, 76, 73, Z(10**6), rd(13)),
        (1208, 95, 97, 91, Z(10000), 94),
        (1242, 108, 110, 107, Z(10**6), rd(13)),
        (1302, 129, 131, 128, Z(10000), 94),
        (1336, 142, 144, 141, Z(10**6), rd(13)),
        (3471, 741, 743, 651, 740, 362)]
    p, d, q = z.Ints("numerator denominator floor")
    for line, upper, dest, a, b, den in sites:
        product = v.ratio(upper, a, b, Z(RADIX))
        same(product, v.ratio(dest, a, b, den), "15 guarded quotient numerator")
        g = v.guard(line+5)
        test = g.path.arg(g.path.num_args()-1)
        same(test, z.Not(v.node(den) <= v.node(upper)), "15 high limb branch")
        same(v.guard(line+7).path, g.path, "15 same quotient branch")
        c = Cut(line)
        c.bind(product, p)
        c.bind(v.node(den), d)
        c.bind(v.node(dest), q)
        enabled = c.read(test)
        checks = z.And(c.read(g.value), c.read(v.guard(line+7).value))
        c.complete()
        pre = z.And(0 <= p, p <= MAX**2, words(d))
        v.proofs.check("high limb branch "+str(line), pre,
                       enabled == (p < RADIX*d))
        v.proofs.check("high limb guard "+str(line), z.And(pre, p < RADIX*d, 0 <= q, q < RADIX),
                       z.And(enabled, checks))
        if line in (715, 3471):
            continue
        down = dest+2
        left = v.node(down)*v.node(den)
        same(v.node(dest+4), left % Z(RADIX), "15 shareUp floor times divisor")
        same(v.node(dest+5), product % Z(RADIX), "15 shareUp original low word")
        m, r = z.Ints("multiple remainder")
        v.block("shareUp on exact low words "+str(line),
                {down:q, left:m, product:p}, [], [down+8],
                z.And(words(q), 0 <= p, p <= MAX**2, 0 <= m, m <= MAX**2,
                      z.Implies(q != MAX, z.And(0 <= r, r < RADIX, p == m+r))),
                lambda result: result == z.If(z.Or(q == MAX, r == 0), q, q+1))


def thresholds(v):
    mark, mm, lock, rate, fee, plain, priced, helps = z.Ints(
        "mark mm lock rate fee plain priced helps")
    pre = z.And(words(mark, mm, lock, rate, fee, plain, priced, helps),
                mark > 0, lock < mm, mm <= CAP, plain <= 1)
    v.block("two takeover thresholds", {56:plain, rd(13):mark, rd(15):rate, rd(27):fee,
            rd(39):mm, rd(41):lock, 86:priced, 120:helps}, [1194, 1300], [94, 126, 128], pre,
            lambda diff, small, need: z.And(diff == excess(rate, fee), small >= 1,
                small == z.If(rate <= fee, MAX, high(ONE, high(priced, helps))),
                need == mm-lock+6+z.If(plain == 1, 0, 2*(mark/10**6))))


def initial_positions(v, long):
    raw, K, J, gain, lock = z.Ints("raw K J gain retained")
    pre = z.And(words(raw, K, J, gain, lock), raw > 0)
    side = 1 if long else 2
    left, right = (ZERO, raw) if long else (raw, ZERO)
    common = {"fn0_calc2":ZERO, "fn1_calc2":Z(side), rd(29):ZERO, rd(36):raw}
    v.block("direction and settled records "+str(long),
            {**common, 184:lock, rd(0):K, rd(3):J, rd(30):ZERO, rd(31):ZERO, rd(34):ZERO,
             rd(37):K if long else J, rd(38):gain}, [],
            [186, 187, 188, 189, 190, 193, 194, 195, 196, 197, 200, 232, 234, 235, 236],
            pre, lambda direction, x, y, a, g, l, u, w, b, h, m, A, B, X, Y: z.And(
                direction == int(long), x == 0, y == left, u == right, w == 0,
                a == (0 if long else J), b == (K if long else 0),
                g == (0 if long else gain), h == (gain if long else 0),
                l == (0 if long else lock), m == (lock if long else 0),
                A == J, B == (K if long else J), X == left, Y == right))
    owed, pool, fund, lent = z.Ints("owed pool fund lent")
    # After replacing verified entry and index selections, at least
    # one actual factor vanishes in every signed settling product.
    v.block("actual zero PnL and retained lock "+str(long),
            {189:ZERO if long else J, 190:ZERO if long else gain, 193:ZERO if long else lock,
             196:K if long else ZERO, 197:gain if long else ZERO, 200:lock if long else ZERO,
             232:J, 234:K if long else J, 235:left, 236:right,
             rd(6):pool, rd(7):fund, rd(8):owed, rd(9):lent},
            v.lines(1668, 2027), [282, 334, 341, 325, 337, 339, 340, 281, 333, 280, 332],
            z.And(pre, words(owed, pool, fund, lent), gain <= owed),
            lambda a, b, g, o, f, p, l, x, y, u, w: z.And(
                a == 0, b == 0, g == gain, o == owed, f == fund, p == pool, l == lent,
                x == (0 if long else gain), y == (gain if long else 0),
                u == (0 if long else lock), w == (lock if long else 0)))


def lending(v):
    pool, fund, lent, owed, gain, other, active, net, product = z.Ints(
        "pool fund lent owed gain other active retained product")
    basis = least(fund+lent, MAX)
    limit = product/10000
    available = pool+least(fund, excess(limit, lent))
    def payable(g):
        return z.If(active == 0, 0, z.If(owed <= available, g, excess(pool, owed-g)))
    pre = z.And(words(pool, fund, lent, owed, gain, other, active, net),
                active <= 1, pool+fund <= MAX, gain+other <= owed, 0 <= product,
                product <= basis*10000, payable(gain) == 0, payable(other) == 0)
    if v.scan:
        term = v.ratio(105, 104, 97, Z(10000))
        v.block("scan payable from UpToDate",
                {rd(9):pool, rd(10):fund, rd(11):owed, rd(12):lent, rd(23):other,
                 rd(30):gain, 100:active, term:product},
                [551, 571, 653], [104, 112], pre,
                lambda base, actual: z.And(base == basis, actual == available))
        return
    first = v.ratio(346, 345, 1, Z(10000))
    final = v.ratio(728, 727, 1, Z(10000))
    for long in (True, False):
        left, right = (ZERO, net) if long else (net, ZERO)
        v.block("fill payable and retained lock "+str(long),
                {337:fund, 339:pool, 340:lent, 325:owed, 341:gain, 4:ONE,
                 281:ZERO if long else gain, 333:gain if long else ZERO, 280:left, 332:right,
                 first:product, final:product}, v.lines(2047, 2135)+[3434, 3454],
                [345, 727, 353, 357, 370, 371, 361, 362, 364, 365, 735],
                z.And(pre, active == 1, other == 0),
                lambda a, b, c, payment, x, y, f, o, p, l, d: z.And(
                    a == basis, b == basis, c == available, payment == 0,
                    x == left, y == right, f == fund, o == owed, p == pool,
                    l == lent, d == available))


def selection(v, role):
    offset = 48*role
    raw, side, K, J, C, D, B, E = z.Ints("raw side K J C D B E")
    pre = z.And(words(raw, side, K, J, C, D, B, E), side <= 2,
                z.Implies(side == 0, raw == 0))
    def pick(x, y):
        return z.If(raw == 0, 0, z.If(side == 1, x, y))
    v.block("scan selected index and units "+str(role),
            {rd(21+role*7):raw, "fn"+str(role)+"_calc2":side,
             rd(2):K, rd(3):C, rd(4):B, rd(5):J, rd(6):D, rd(7):E},
            [241+164*role], [offset+k for k in (4, 6, 8, 9)], pre,
            lambda index, interest, basis, units: z.And(index == pick(K, J),
                interest == pick(C, D), basis == pick(B, E), units == raw))


def margin(v, role):
    # Same schedule at both scan slots and on the two post-fill sides.
    if v.scan:
        k, n, start = 10+48*role, 9+48*role, 251+164*role
        oi, basis, im = k-4, k-2, k+21
    else:
        k, n, start = 560+40*role, 544+5*role, 2825+144*role
        oi, basis, im = k-2, k-1, k+20
    key = str(k)
    v.ratio(k+1, n, oi, basis, True)
    x, o, b, up = z.Ints("raw oi basis contracts_up")
    v.block("actual contractsUp "+key, {n:x, oi:o, basis:b, k+1:up},
            [start, start+2], [k+3],
            z.And(words(x, o, b, up), x <= b, o <= OI, up <= o),
            lambda value: z.And(value == z.If(b <= o, x, up), value <= o))
    gross, maint, init = z.Ints("gross maintenance initial")
    first = v.ratio(k+4, k+3, rd(13), Z(1000000), True)
    second = v.ratio(k+6, k+5, rd(15), Z(10000), True)
    third = v.ratio(im-1, k+5, rd(14), Z(10000), True)
    pre = z.And(0 <= gross, gross <= VALUE*10**6, 0 <= maint, maint <= init,
                init <= ((gross+999999)/1000000)*10000)
    v.block("rounded margin operands "+key, {first:gross, second:maint, third:init},
            [start+7, start+10, start+(59 if v.scan else 55)], [k+5, k+7, im], pre,
            lambda value, m, i: z.And(value == (gross+999999)/1000000,
                m == (maint+9999)/10000, i == (init+9999)/10000, m <= i, i <= VALUE))
    u, y, cut, new, m, i, a, b, minimum, raw = z.Ints(
        "old_up post_up cut new_cut maintenance_before initial_before maintenance_after initial_after minimum units")
    pre = z.And(words(u, y, m, i, a, b, minimum, raw), y <= u, u <= OI, a <= m, b <= i,
                m <= i, a <= b, i <= VALUE, 0 < minimum, minimum <= VALUE,
                0 <= cut, cut <= 1, 0 <= new, new <= 1, z.Implies(raw > 0, new <= cut))
    def cache(count, flag, value):
        return high(minimum, value+z.If(flag == 1, (count+1999999)/2000000, 0))
    old_mm, old_im = cache(u, cut, m), cache(u, cut, i)
    if v.scan:
        index, entry, locked, free = z.Ints("index entry locked free")
        mm, initial = z.If(raw == 0, 0, old_mm), z.If(raw == 0, 0, old_im)
        j = 7*role
        pre = z.And(pre, words(index, entry, locked, free), z.Or(raw == 0, entry == index),
                    locked <= mm, z.Or(free == 0, locked == mm))
        v.block("UpToDate actual old margins "+key,
                {n:raw, k-6:index, k:1-cut, k+3:u, k+7:m, im:i, rd(16):minimum,
                 rd(22+j):entry, rd(24+j):mm, rd(25+j):initial, rd(26+j):locked, rd(role):free},
                [start+r for r in (40, 80, 103, 104, 105, 106, 108)], [k+19, k+29], pre,
                lambda x, y: z.And(x == mm, y == initial, x <= y, y <= CAP))
    else:
        v.block("both checked margins below cached amounts "+key,
                {k:1-new, k+3:y, k+7:a, im:b, n:raw, rd(16):minimum},
                [start+40, start+76], [k+18, k+28], pre,
                lambda x, t: z.And(x == z.If(raw == 0, 0, cache(y, new, a)),
                    t == z.If(raw == 0, 0, cache(y, new, b)), x <= t,
                    x <= old_mm, t <= old_im, old_mm <= old_im, old_im <= CAP))


def split(v, long):
    # Equal OI on both sides follows from Sane. On a full close,
    # retirement is the whole actual row instead of ceil(q*b/o).
    o, b, other, x, added, gone, h, q, legs, lock, share = z.Ints(
        "oi basis other units issued retired held qty legs lock share")
    pre = z.And(words(o, b, other, x, added, gone, h, q, legs, lock, share),
                0 < q, q <= h, h <= o, o <= OI, o <= b, o <= other,
                b <= RAW, other <= RAW, 0 < added, added <= gone, gone <= x, x <= b,
                z.Implies(q == h, gone == x), z.Implies(b == o, z.And(added == q, x == h, gone == q)),
                1 <= legs, legs < 2**63, share <= lock)
    L, S = (b, other) if long else (other, b)
    left, right = (ZERO, x) if long else (x, ZERO)
    for dest, first, second, den, up in (
            (57, 55, 53, 54, False), (177, 163, 54, 53, True), (180, rd(41), 179, 55, False),
            (202, 188, rd(4), rd(5), False), (206, 194, rd(1), rd(2), False),
            (384, 379, rd(2), rd(1), False), (388, 376, rd(2), rd(1), True),
            (404, 399, rd(5), rd(4), False), (408, 397, rd(5), rd(4), True)):
        v.ratio(dest, first, second, den, up)
    product, rate = z.Ints("marked fee_product")
    price = v.ratio(172, 163, rd(13), Z(1000000))
    fee = v.ratio(174, 173, rd(27), Z(10000))
    v.block("held quantity full retirement and debit "+str(long),
            {"fn1_calc2":Z(1 if long else 2), rd(36):x, rd(1):o, rd(2):L, rd(4):o,
             rd(5):S, rd(41):lock, 57:h, 163:q, 177:gone, 180:share, price:product, fee:rate},
            [1105, 1107, 1111, 1423, 1426, 1432, 1434, 1438, 1440], [53, 54, 55, 59, 179, 183, 184],
            z.And(pre, 0 <= product, product <= VALUE*10**6, 0 <= rate, rate <= (product/1000000)*10000),
            lambda O, B, X, H, G, F, N: z.And(O == o, B == b, X == x, H == h, G == gone,
                F == least(rate/10000, share), F <= lock, N == lock-F))
    after = b-gone+added
    remain = x-gone
    inputs = {163:q, rd(1):o, rd(2):L, rd(4):o, rd(5):S, rd(10):legs, 187:ZERO, 188:left,
              194:right, 195:ZERO, 235:left, 236:right, 202:ZERO if long else h,
              206:h if long else ZERO, 384:added if long else ZERO, 388:gone if long else ZERO,
              404:ZERO if long else added, 408:ZERO if long else gone}
    v.block("actual split and post basis "+str(long), inputs,
            v.lines(1552, 1568)+v.lines(2194, 2296)+[2723, 2787],
            [213, 218, 219, 220, 392, 412, 394, 414, 544, 549, 553, 558, 559, 598, 599], pre,
            lambda close, move, opened, side, O, P, A, B, X, Y, live, C, D, E, F: z.And(
                close == 0, move == q, opened == 0, side == int(long), O == o, P == o,
                A == (after if long else other), B == (other if long else after),
                X == (added if long else remain), Y == (remain if long else added),
                live == legs+z.If(remain != 0, 1, 0), C == o, E == o,
                X <= D, Y <= F, z.Implies(X != 0, D == after), z.Implies(Y != 0, F == after)))


def trading(v):
    q, oi, cap, product, cost, move, reward = z.Ints("qty oi cap gross cost move reward")
    pre = z.And(words(q, oi, cap, reward), 0 < q, q <= oi, oi <= OI,
                0 <= product, product <= VALUE*10**6, 0 <= move, move <= MAX*10000)
    changed = v.ratio(222, rd(13), 221, Z(10000))
    gross = v.ratio(418, 417, rd(13), Z(1000000), True)
    v.block("no opening at the mark", {changed:move, gross:product, 213:ZERO, 163:q,
            219:ZERO, 4:ONE, 392:oi, 412:oi, rd(19):cap}, [1626, 1637, 1643, 2304, 2321],
            [224, 228, 417], pre,
            lambda x, y, z0: z.And(x == 1, y == 1, z0 == oi))
    first = v.ratio(451, 450, rd(13), Z(1000000), True)
    second = v.ratio(457, 456, rd(13), Z(1000000), True)
    for long in (True, False):
        v.block("zero spread and trading charges "+str(long),
                {163:q, 220:Z(int(long)), 218:q, 219:ZERO, rd(11):reward,
                 first:cost if long else ZERO, second:ZERO if long else cost},
                v.lines(2414, 2458), [450, 456, 448, 461, 462, 464],
                z.And(pre, 0 <= cost, cost <= product),
                lambda a, b, x, y, h, r: z.And(a == (q if long else 0), b == (0 if long else q),
                    x == 0, y == 0, h == 0, r == reward))


def verify(tag, t, source):
    require(tag == 15 and t.typed and t.group_size == 16 and not t.calls and
            sha256(source.encode()).hexdigest() == PINS[15][1], "15 typed economic source")
    e, proofs = Edges(tag, t), Proofs()
    division_laws()
    for i in range(16):
        scan, fill = (Visit(e, proofs, (i,), before) for before in (True, False))
        # Report independent obligations at this visit together. A
        # failed block must not provide any premise for another block.
        jobs = [(saturating, v, ()) for v in (scan, fill)]
        jobs += [(lending, v, ()) for v in (scan, fill)]
        jobs += [(selection, scan, (r,)) for r in range(2)]
        jobs += [(margin, v, (r,)) for v in (scan, fill) for r in range(2)]
        jobs += [(thresholds, fill, ()), (trading, fill, ())]
        jobs += [(test, fill, (long,)) for test in (initial_positions, split)
                 for long in (True, False)]
        failures = []
        for test, visit, args in jobs:
            try:
                test(visit, *args)
            except Exception as exc:
                exc.add_note(f"{test.__name__} scan={visit.scan} row={i} arguments={args}")
                failures.append(exc)
        if failures:
            raise ExceptionGroup("15 economic implications", failures)
        # The remaining checked guards are substituted together with
        # their live header and cash results by take_join.verify.
        linked = {955, 984, 985, 987, 1008, 1046, 1074, 1421, 3502, 3504, 3517}
        linked.update(fill.lines(3263, 3353))
        expected = set(scan.lines(197, 781)+fill.lines(928, 3523))
        require(scan.checked | fill.checked | linked == expected, "15 economic guard gap")
    return dict(selector=15, targets=["TakeoverText.Works"], source_sha256=PINS[15][1],
                scope=__doc__, dependencies=["take_join", "current_takeover_admission",
                "decoded records and lookup"], formal_equivalence=False)
