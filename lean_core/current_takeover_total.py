"""TakeoverText.Works: compose the hit's queries, split and margin check.

All visits use the verifier's own typed DAG. For the six Lean shareUp
calls use the same guarded quotient and low words as Settle.shareUp.
The quota, proportional debit and actual changes of basis are checked
on the same side, including a full retirement with fractional residue.
The two posted margins and both cash balances use one top-up, with no
positive credit premise. The cut at the changed denominator uses the
Euclidean quotient laws and ordered products of the companion proofs.

Scope is the unique hit of the sufficient direction. The surrounding
loader, scan, lookup, settled gain and price lemmas are still needed.
This is a check on decoded records, not a Lean translation theorem.
"""
from hashlib import sha256

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_offer_state import Edges, same
from current_takeover_path import CAP, OI, RAW, VALUE, excess, high
from source_offer import PINS
from take_full import RADIX, Visit, rd
from take_join import Cut, HEADERS, Proofs


Z = z.IntVal
ZERO = Z(0)
SHARES = (
    # high limb, numerator factors, denominator, first instruction
    (61, rd(16), Z(10000), rd(15), 1112),
    (74, 73, Z(10**6), rd(13), 1146),
    (95, 91, Z(10000), 94, 1208),
    (108, 107, Z(10**6), rd(13), 1242),
    (129, 128, Z(10000), 94, 1302),
    (142, 141, Z(10**6), rd(13), 1336),
)


def share(v, hi, a, b, d, first):
    # shareDown checks d > high before it divides, even when the rate
    # difference is zero. Only the live quotient has to fit. Its bound
    # follows from p < R*d and q*d <= p (take_full.division_laws).
    numerator = v.ratio(hi, a, b, Z(RADIX))
    same(numerator, v.ratio(hi+2, a, b, d), "15 one numerator")
    p, den, q = z.Ints("product divisor ordinary_quotient")
    enabled = p < RADIX*den
    down = z.If(enabled, q, MAX)
    pre = z.And(0 <= p, p <= MAX**2, words(den), z.Implies(enabled, words(q)))
    v.block("shareDown including disabled division "+str(first),
            {numerator:p, d:den, hi+2:q}, [first+5, first+7], [hi+4], pre,
            lambda got: z.And(got == down, words(got), z.Implies(den == 0, got == MAX)))
    # The low words are deliberately *not* compared as unbounded products.
    # TakeoverWords.number uses the query's own two UInt64 multiplications.
    same(v.node(hi+6), v.node(hi+4)*v.node(d) % Z(RADIX), "15 rounded multiple")
    same(v.node(hi+7), numerator % Z(RADIX), "15 original low product")
    l, r = z.Ints("multiple_low product_low")
    v.block("shareUp with both low words "+str(first),
            {hi+4:q, hi+6:l, hi+7:r}, [], [hi+12], words(q, l, r),
            lambda result: z.And(words(result), result == z.If(z.Or(q == MAX, l == r), q, q+1)))


def queries(v):
    # Only contract-conversion and shareUp results are abstract here.
    # Prove that the inputs of the next division, the requested piece
    # and the piece guard use those exact registers in the expected order.
    for args in SHARES:
        share(v, *args)
    mark, rate, fee, mm, lock, priced, helps, enough, asked, held, basis, oi = z.Ints(
        "mark rate fee mm lock priced helps enough asks held basis oi")
    rounded = 6 + z.If(basis == oi, 0, 2*(mark/10**6))
    small = z.If(rate == fee, MAX, high(1, high(priced, helps)))
    target = high(small, enough)
    needed = z.If(excess(held, target) <= small, held, target)
    qty = least(asked, needed)
    allowed = z.Or(qty == needed, z.And(small <= qty, small <= (held-qty)/2))
    domain = z.And(words(mark, rate, fee, mm, lock, priced, helps, enough, asked, held,
                         basis, oi), 0 < mark, mark <= 10**12, fee <= rate, rate <= 10000,
                   lock < mm, mm <= CAP, 0 < held, held <= oi, oi <= basis, asked > 0)
    wire = v.e.one("let", "arg0", v.row).value
    inputs = {53:oi, 54:basis, 59:held, rd(13):mark, rd(15):rate, rd(27):fee,
              rd(39):mm, rd(41):lock, 86:priced, 120:helps, 154:enough, wire:asked}
    # A bidirectional comparison catches both an extra acceptance and
    # a refusal. The latter alone would be enough for Works.
    guard = v.guard(1421)
    same(guard.path, v.gate, "15 quantity test on every hit")
    v.block("both thresholds through actual piece admission", inputs,
            [1194, 1300], [91, 94, 128, 126, 161, 163, guard.value], domain,
            lambda pad, difference, short, minimum, need, selected, accepted: z.And(
                pad == rounded, difference == rate-fee, short == mm-lock+rounded,
                words(pad, difference, short), minimum == small, minimum >= 1,
                need == needed, selected == qty, 0 < selected, selected <= held,
                accepted == allowed, z.Implies(rate == fee, need == held)))


def split_bounds(x, b, o, h, q, a, c):
    return z.And(0 < q, q <= h, h <= o, o <= b, x <= b, 0 < a, a <= c, c <= a+1,
                 c <= x, x+o <= b+h, q <= a, z.Implies(q < h, c < x),
                 z.Implies(b == o, z.And(h == x, a == q, c == q)))


def euclidean():
    # The same generated tuple of inequalities is instantiated over the
    # reals for product reasoning, and over the integers for the strict
    # one-unit gaps. No user-supplied quotient estimates are consumed.
    def bounds(x, b, o, h, q, a, c):
        return z.And(h < o+1, a > 0, a <= c, c < a+2, c < x+1,
                     x+o < b+h+1, q < a+1, z.Implies(q+1 <= h, c < x),
                     z.Implies(b == o, z.And(h <= x, x < h+1, a <= q, q <= c, c < q+1)))
    names = "old_units old_basis oi held qty added retired_ceil"
    x, b, o, h, q, a, c = args = z.Reals(names)
    # h = floor(x*o/b), a = floor(q*b/o), c = ceil(q*b/o). These are
    # the exact three products and divisors checked at the use sites.
    pre = z.And(0 < x, x <= b, 0 < o, o <= b, 1 <= q, q <= h,
                h*b <= x*o, x*o < (h+1)*b, a*o <= q*b, q*b < (a+1)*o,
                (c-1)*o < q*b, q*b <= c*o)
    prove("15 floor and ordinary ceil before full retirement", pre, bounds(*args), "QF_NRA")
    x, b, o, h, q, a, c = args = z.Ints(names)
    prove("15 integer inputs to the actual two splits",
          z.And(bounds(*args), x <= b, 0 < o, o <= b, 1 <= q, q <= h),
          split_bounds(*args))
    # Connect the two products of each new rate calculation to the
    # old one. For both pairs the price and both rates must be shared.
    y, u, oi, price = z.Reals("new_count old_count oi mark")
    prove("15 compared notionals from one mark",
          z.And(0 <= y, y <= u, u <= oi, price >= 0, oi*price <= VALUE*10**6),
          z.And(0 <= y*price, y*price <= u*price, u*price <= VALUE*10**6), "QF_NRA")
    m, i = z.Reals("mm_rate im_rate")
    prove("15 both pairs of margin products",
          z.And(0 <= y, y <= u, 0 <= m, m <= i, i <= 10000),
          z.And(0 <= u*m, u*m <= u*i, u*i <= u*10000,
                0 <= y*m, y*m <= y*i, y*m <= u*m, y*i <= u*i), "QF_NRA")


def split(v, long):
    # In particular c177 is the *ordinary ceil*, NOT the value after the
    # override. c179, c390 and c410 must themselves select the full row.
    x, b, other, o, h, q, a, c, legs = z.Ints("x b other o held qty issued ceil legs")
    lock, share_due, gross, nominal = z.Ints("lock share_due notional nominal")
    gone = z.If(q == h, x, c)
    post = b-gone+a
    debit = least(nominal, share_due)
    pre = z.And(words(x, b, other, o, h, q, a, c, legs, lock, share_due, gross, nominal),
                split_bounds(x, b, o, h, q, a, c), o <= OI, b <= RAW, o <= other, other <= RAW,
                share_due <= lock, 1 <= legs, legs < 2**63)
    for dest, u, w, den, up in (
            (57, 55, 53, 54, False), (172, 163, rd(13), Z(10**6), False),
            (174, 173, rd(27), Z(10000), False), (177, 163, 54, 53, True),
            (180, rd(41), 179, 55, False), (202, 188, rd(4), rd(5), False),
            (206, 194, rd(1), rd(2), False), (384, 379, rd(2), rd(1), False),
            (388, 376, rd(2), rd(1), True), (404, 399, rd(5), rd(4), False),
            (408, 397, rd(5), rd(4), True)):
        v.ratio(dest, u, w, den, up)
    left, right = (b, other) if long else (other, b)
    # Both directions get the same piece, the same upward division
    # for the lock and the retirement, and the same old contracts.
    data = {"fn0_calc2":ZERO, "fn1_calc2":Z(1 if long else 2), rd(29):ZERO, rd(36):x,
            rd(1):o, rd(2):left, rd(4):o, rd(5):right, rd(10):legs, rd(41):lock,
            57:h, 163:q, 172:gross, 174:nominal, 177:c, 180:share_due,
            202:ZERO if long else h, 206:h if long else ZERO, 384:a if long else ZERO,
            388:c if long else ZERO, 404:ZERO if long else a, 408:ZERO if long else c}
    guards = (v.lines(1105, 1111)+v.lines(1422, 1441)+v.lines(1552, 1568)
              +v.lines(2194, 2296)+[2723, 2787])
    results = [53, 54, 55, 59, 179, 183, 184, 376, 379, 397, 399, 390, 410,
               392, 412, 394, 414, 544, 549, 553, 558, 559, 598, 599]

    def expected(O, B, X, H, G, F, N, ql, al, qs, opened_short, gl, gs, ol, os, bl, bs,
                 bid, ask, live, ob, db, oa, da):
        y, w = (bid, ask) if long else (ask, bid)
        return z.And(O == o, B == b, X == x, H == h, G == gone,
                     ql == al, qs == opened_short, ql == (q if long else 0), qs == (0 if long else q),
                     gl == (G if long else 0), gs == (0 if long else G),
                     F == debit, N+F == lock, ol == o, os == o,
                     bl == (post if long else other), bs == (other if long else post),
                     y == a, w == x-G, (w == 0) == (q == h), live == legs+z.If(w == 0, 0, 1),
                     ob == o, oa == o, o <= post, post <= b, o <= db, o <= da,
                     z.Implies(bid != 0, db == post), z.Implies(ask != 0, da == post),
                     z.Implies(b == o, post == o))
    v.block("same fee and retirement through both margin denominators "+str(long),
            data, guards, results, pre, expected)


def bounded(mm, im, maintenance, initial):
    """Postcondition of each repricing and the exact premise of the purse law."""
    return z.And(words(mm, im, maintenance, initial), mm <= im, im <= CAP,
                 maintenance <= mm, initial <= im, maintenance <= initial)


def repricing(scan, v, second):
    # Link the original loser's actual cached amounts to EACH new
    # position. Keep both rate products on their own rounded notional.
    # The adjacent division lemmas use a common price and rates.
    n, k = (549, 600) if second else (544, 560)
    for r in (13, 14, 15, 16):
        same(scan.node(rd(r)), v.node(rd(r)), "15 same repricing terms")
    scan.ratio(59, 57, 54, 56, True)
    v.ratio(k+1, n, k-2, k-1, True)
    old_units, units, b, d, oi, old_count, count, minimum = z.Ints(
        "old_units new_units old_basis new_basis oi old_count new_count minimum")
    old_g, old_m, old_i, g, m, i = z.Ints(
        "old_gross old_maintenance old_initial gross maintenance initial")
    c = Cut(("15 old and new margins", v.row, second))
    c.bind(v.node(rd(16)), minimum)
    for visit, count_reg, amount, original, mm, im, first, last, upper, rate, target in (
        (scan, 61, 57, old_units, 65, 79, 54, 56, old_count, old_m, old_i),
        (v, k+3, n, units, k+7, k+20, k-2, k-1, count, m, i)):
        c.bind(visit.node(amount), original)
        c.bind(visit.node(first), oi)
        c.bind(visit.node(last), b if visit.scan else d)
        c.bind(visit.node(count_reg), upper)
        # The two rate computations divide the SAME marked amount.
        gross = visit.ratio(count_reg+1, count_reg, rd(13), Z(10**6), True)
        c.bind(gross, old_g if visit.scan else g)
        c.bind(visit.ratio(mm-1, count_reg+2, rd(15), Z(10000), True), rate)
        c.bind(visit.ratio(im-1, count_reg+2, rd(14), Z(10000), True), target)
        # Both notional and the two rates must be checked even when
        # the principal is zero. Keep the actual u128 checks.
    old_pair = tuple(c.read(scan.node(a)) for a in (77, 87))
    new_pair = tuple(c.read(v.node(a)) for a in (k+18, k+28))
    guards = []
    for visit, origin, offsets in ((scan, 415, (7, 10, 40, 59, 80)),
                                   (v, 2969 if second else 2825, (7, 10, 40, 55, 76))):
        for off in offsets:
            event = visit.guard(origin+off)
            same(event.path, visit.gate, "15 unconditionally checked pricing")
            guards.append(c.read(event.value))
    c.complete()
    # For a cleared position the selected basis may be the opposite
    # side's. For a live one both the new units and denominator are
    # from split(). The price/rate inequalities are the monotonicity
    # cuts for the exact products identified above.
    pre = z.And(0 < oi, oi <= OI, oi <= b, b <= RAW, oi <= d, d <= RAW,
                0 < old_units, old_units <= b, 0 <= units, units <= d,
                z.Implies(units != 0, d <= b), 0 <= count, count <= old_count,
                old_count <= oi, 0 < minimum, minimum <= VALUE,
                0 <= g, g <= old_g, old_g <= VALUE*10**6,
                0 <= old_m, old_m <= old_i, old_i <= ((old_g+999999)/10**6)*10000,
                0 <= m, m <= i, m <= old_m, i <= old_i)
    v.proofs.check("both new margins bounded by the actual scan "+str(second), pre,
                   z.And(*guards, bounded(*old_pair, *new_pair),
                         z.Implies(units == 0, z.And(*(a == 0 for a in new_pair)))))


def purse(v, long):
    # Pass the four bounded repricings through the two physical writes,
    # both cash registers and all the local solvency guards at once.
    free, T, I, L, M, J, lock, mm, im, t, a, l, b, fee, vault, credit = z.Ints(
        "free T I L M J lock mm im t a l b fee vault credit")
    ready = z.And(words(free, T, I, L, M, J, lock, fee, vault, credit),
                  T <= I, I <= 7*CAP, L <= M, M <= J, J <= 7*CAP, lock < mm,
                  I+im <= free+T, free+T+L+lock <= vault, fee <= lock)
    domain = z.And(ready, bounded(mm, im, t, a), bounded(mm, im, l, b))
    e, row = v.e, v.row
    c = Cut(("15 computed margins into money", row, long))
    for name, value in zip(HEADERS, (free, T, T, I, ZERO, L+lock, M+mm, J+im), strict=True):
        c.bind(e.one("set", "st_"+name, row).before, value)
    for n, value in ((32, ZERO), (33, ZERO), (34, ZERO), (39, mm), (40, im), (41, lock)):
        c.bind(v.node(rd(n)), value)
    # take_full.initial_positions, lending and trading give zero debts
    # and charges. The fee is the debit at register 183 of this visit.
    for n, value in ((183, fee), (186, Z(int(long))), (282, ZERO), (334, ZERO),
                     (370, ZERO if long else lock-fee), (371, lock-fee if long else ZERO),
                     (448, ZERO), (461, ZERO), (462, ZERO), (750, credit),
                     (578, t if long else l), (588, a if long else b),
                     (618, l if long else t), (628, b if long else a)):
        c.bind(v.node(n), value)
    checks = []
    for line in v.lines(3263, 3353)+[3502, 3504, 3517]:
        guard = v.guard(line)
        same(guard.path, v.gate, "15 purse check on each hit")
        checks.append(c.read(guard.value))
    ct, cl = (c.read(e.one("set", "st_cap"+name, row).value) for name in ("T", "L"))
    rows = []
    for role in ("taker", "loser"):
        records = e.writes[role][12*row[0]+9:12*row[0]+12]
        rows.append(tuple(c.read(event.value) for event in records))
    (mt, it, lt), (ml, il, ll) = rows
    locked, needed, initial, gap = (c.read(v.node(n)) for n in (722, 699, 701, 755))
    c.complete()
    v.proofs.check("same margin writes, canCarry and cash "+str(long), domain,
                   z.And(*checks, words(ct, cl, lt, ll), mt == t, it == a, ml == l, il == b,
                         lt == mt, ll <= ml, locked == T+lt, needed == T+mt, initial == I+it,
                         gap == 0, initial <= ct+locked, ct+lt == free+fee,
                         cl+ll+fee == lock, ct+locked+cl+L+ll == free+T+L+lock))


def verify(tag, t, source):
    require(tag == 15 and t.typed and t.group_size == 16 and not t.calls and
            sha256(source.encode()).hexdigest() == PINS[15][1], "15 actual hit source")
    e, proofs = Edges(tag, t), Proofs()
    euclidean()
    for i in range(16):
        scan = Visit(e, proofs, (i,), True)
        v = Visit(e, proofs, (i,), False)
        queries(v)
        for long in (True, False):
            split(v, long)
            repricing(scan, v, long)
            purse(v, long)
    return dict(selector=15, targets=["TakeoverText.Works"], source_sha256=PINS[tag][1],
                scope=__doc__, uniform_implications=len(proofs.done),
                dependencies=["take_full", "take_join", "take_gain",
                              "current_takeover_admission"], formal_equivalence=False)
