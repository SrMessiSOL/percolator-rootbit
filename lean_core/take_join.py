"""TakeoverText.Works, the unique request in the two Rootbit traversals.

Use the actual bounded-path event DAG, with simultaneous substitution
at register boundaries. Prove the scan invariant at every transition,
then the hit invariant for arbitrary order and padding. In particular
the fill sees *all* eligible gains, including those after the request.
The clock, packed counter and eight pre-fill headers belong to this
call. The final length and single-fill checks use the resulting counter.

Uses the decoded Sane rows, lookup and memory results of the offer
proofs and the scalar conversion and margin cuts in
current_takeover_admission. Those scalar cuts are still a manual
composition with the program's widened arithmetic.
"""
from hashlib import sha256

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_offer_state import Edges, same
from current_takeover_path import CAP, UNIT, excess, high
from source_offer import PINS


ZERO = z.IntVal(0)
HEADERS = ("capT", "lockT", "mmT", "imT", "capL", "lockL", "mmL", "imL")
SCAN = ("flags", "gains", "other")


class Cut:
    """Keep all operations above the cut in their original order."""
    def __init__(self, label):
        self.label = label
        self.leaves = {}
        self.memo = {}
        self.used = set()

    def bind(self, node, value):
        key = node.get_id()
        require(not z.is_int_value(node) and key not in self.leaves and not self.memo,
                ("15 overlapping or late substitution", self.label))
        self.leaves[key] = (node, value)

    def read(self, node, depth=0):
        key = node.get_id()
        if key in self.leaves:
            self.used.add(key)
            return self.leaves[key][1]
        if key in self.memo:
            return self.memo[key]
        if z.is_int_value(node) or z.is_true(node) or z.is_false(node):
            return node
        require(depth < 100 and z.is_app(node) and node.num_args() and not z.is_array(node),
                ("15 unbound dependency", self.label, str(node.decl().name()), depth))
        result = node.decl()(*(self.read(x, depth+1) for x in node.children()))
        self.memo[key] = result
        return result

    def complete(self):
        require(self.used == self.leaves.keys(),
                ("15 disconnected operand", self.label,
                 [str(self.leaves[k][1]) for k in self.leaves.keys()-self.used]))


class Proofs:
    """Reuse a proof only for the identical substituted implication."""
    def __init__(self):
        self.done = {}

    def check(self, name, domain, conclusion):
        law = z.Implies(domain, conclusion)
        if name in self.done:
            same(law, self.done[name], "15 nonuniform instance "+name)
        else:
            prove("15 "+name, domain, conclusion)
            self.done[name] = law


def visits(e):
    # Base cases, write activation, exact joins including disabled
    # iterations, and transition from the first loop into the second.
    t = e.trace
    for k, name in enumerate(HEADERS):
        role = ("taker", "loser")[k//4]
        field = ("cash", "locked", "mm", "im")[k % 4]
        same(e.one("var", "st_"+name).value, t.initial[role+"."+field], "15 header base")
    for key in SCAN:
        same(e.one("var", "st_"+key).value, ZERO, "15 scan base")
    for i in range(16):
        row = (i,)
        wire = e.one("let", "arg0", row)
        enabled = i < t.length
        hit = z.And(enabled, wire.value != ZERO)
        same(wire.path, enabled, "15 scan enabled")
        first, second = e.get("let", "leg_value", row)
        same(wire.value, first.value, "15 wire input")
        same(first.value, second.value, "15 same request")
        for key in HEADERS+SCAN+("slot",):
            changes = e.get("set", "st_"+key, row)
            same(changes[-1].path, hit, "15 single fill gate")
            if key in SCAN:
                same(changes[0].path, enabled, "15 scan gate")
            if key in ("gains", "other", "slot"):
                same(changes[-1].before, changes[-1].value, "15 stable register")
    e.carries()


def scan(e, proofs, row):
    # P(j) consists of a count min(j,n), no stale flag, and two
    # saturated sums over the enabled prefix. The second sum includes
    # only the taker's non-hit credits. It is only used as a word below.
    i, = row
    n, slot, mark, last, age, status, side, units, gain, credit, request = z.Ints(
        "n slot mark last age status side units gain credit request")
    gains, other = z.Ints("gains other") if i else (ZERO, ZERO)
    count = least(i, n)
    live = status == 0
    young = z.And(mark > 0, slot <= last + age)
    priced = z.Implies(z.And(live, z.Or(side == 1, side == 2), units != 0), young)
    c = Cut(("scan", row))
    for name, value in (("arg0", request), ("arg1", slot), ("read_13", mark),
                        ("read_18", last), ("read_19", age), ("fn2_calc99", status),
                        ("fn0_calc2", side)):
        c.bind(e.one("let", name, row).value, value)
    # These are the selected words, including zero on a missed lookup.
    for name, index, value in (("fn0_calc5", 1, units), ("fn2_calc145", 0, gain),
                               ("fn2_calc162", 0, credit)):
        c.bind(e.get("set", name, row)[index].value, value)
    scan_rows = [e.get("set", "st_"+key, row)[0] for key in SCAN]
    incoming = (count*UNIT, least(gains, MAX), least(other, MAX))
    if i:
        for event, value in zip(scan_rows, incoming, strict=True):
            c.bind(event.before, value)
    flags_out, gains_out, other_out = [c.read(event.value) for event in scan_rows]
    c.complete()
    enabled = i < n
    pre = z.And(1 <= n, n <= 16, words(slot, mark, last, age, status, side, units,
                gain, credit, request), status < 256, side <= 2,
                gains >= 0, other >= 0, z.Implies(enabled, priced))
    earned = z.If(z.And(enabled, live, young), gain, 0)
    credited = z.If(z.And(enabled, request == 0), credit, 0)
    # e.carries proved the conditional joins, including the cross-loop edge.
    proofs.check("scan prefix "+str(i), pre, z.And(
        z.If(enabled, flags_out, incoming[0]) == least(i+1, n)*UNIT,
        z.If(enabled, gains_out, incoming[1]) == least(gains+earned, MAX),
        z.If(enabled, other_out, incoming[2]) == least(other+credited, MAX)))


def singleton(e, proofs):
    # Call.asked.length = 1. For any prefix of the actual filtered
    # request vector there can be at most one hit. A hit sees no
    # previous hits and therefore all eight original header words.
    n = z.Int("n")
    wire = z.IntVector("asks", 16)
    hit = [z.And(i < n, wire[i] != 0) for i in range(16)]
    count = [ZERO]
    for gate in hit:
        count.append(count[-1] + z.If(gate, 1, 0))
    pre = z.And(1 <= n, n <= 16, words(*wire), count[-1] == 1)
    proofs.check("asked singleton prefixes", pre, z.And(*[
        z.And(0 <= count[i], count[i] <= 1, z.Implies(hit[i], count[i] == 0),
              z.Implies(hit[i], wire[i] > 0)) for i in range(16)]))
    prior, original, replacement, visits = z.Ints("prior original replacement visits")
    take = z.Bool("take")
    after = visits + z.If(take, 1, 0)
    # This induction also works for a register that the fill modifies
    # arbitrarily. It never assumes an unavailable prior fill result.
    invariant = z.And(1 <= n, n <= 16, visits >= 0, after <= 1,
                      z.Implies(visits == 0, prior == original))
    for i in range(16):
        counter = e.get("set", "st_flags", (i,))[-1]
        c = Cut(("counter", i))
        c.bind(counter.before, n*UNIT + visits)
        bumped = c.read(counter.value)
        c.complete()
        proofs.check("first fill and counter induction", invariant, z.And(
            z.Implies(take, z.And(prior == original, visits == 0)),
            z.Implies(after == 0, z.If(take, replacement, prior) == original),
            z.If(take, bumped, n*UNIT+visits) == n*UNIT+after))
    final = Cut("finish")
    final.bind(e.trace.env["st_flags"], n*UNIT+count[-1])
    final.bind(e.trace.wire_len, 1+8*n)
    checks = []
    for line in (3729, 3739):
        ev = e.guards[line, ()]
        require(z.is_true(ev.path), "15 conditional finish guard")
        checks.append(final.read(ev.value))
    final.complete()
    proofs.check("actual singleton and wire length checks", pre, z.And(*checks))


def fill_guard(e, row, line):
    gate = e.one("let", "step_tail_0", row).path
    event = e.guards[line, row]
    same(event.path, gate, "15 unconditionally checked at hit "+str(line))
    return event.value


def register(e, row, number):
    """Read a let or a single if/else join under its declaration path."""
    name = "step_fn2_calc"+str(number)
    if e.get("let", name, row):
        return e.one("let", name, row).value
    writes = e.get("set", name, row)
    require(len(writes) in (1, 2), ("15 expected one branch", number))
    test = writes[0].path
    require(z.is_and(test), ("15 unconditional first branch", number))
    alternative = writes[1].value if len(writes) == 2 else e.one("var", name, row).value
    term = z.If(test.arg(test.num_args()-1), writes[0].value, alternative)
    # A temporary may exist only in a subbranch of an enabled fill.
    # The quotient at 741, for example, reads 740 only if 737 is zero.
    e.local(row, number, term, e.one("var", name, row).path)
    return term


def trigger(e, proofs, row):
    # Use SumsExact with the hit removed and VaultCovers projected to
    # the loser. The stale bit was excluded for the entire first pass.
    n, slot, mark, last, age, raw, gain, gains = z.Ints(
        "n slot mark last age raw gain gains")
    cash, locked, total, mm, lock, vault = z.Ints("cash locked total mm lock vault")
    side, unused = z.Ints("side unused")
    allowed = z.And(1 <= n, n <= 16, words(slot, mark, last, age, raw, gain, cash,
        locked, total, mm, lock, vault), mark > 0, slot <= last+age,
        gains >= 0, raw > 0, z.Or(side == 1, side == 2),
        lock <= locked, cash+locked <= vault, lock < mm, mm <= CAP,
        z.Or(cash == 0, lock == mm),
        z.Or(cash+locked+gains < total, cash+lock+gain < mm*3/5))
    c = Cut(("CanBeTaken", row))
    for key, value in (("capL", cash), ("lockL", locked), ("mmL", total),
                       ("slot", slot), ("flags", n*UNIT), ("gains", least(gains, MAX))):
        c.bind(e.get("set", "st_"+key, row)[-1].before, value)
    for k, value in ((13, mark), (25, last), (26, age), (29, ZERO), (36, raw),
                     (38, gain), (39, mm), (41, lock)):
        c.bind(e.one("let", "step_read_"+str(k), row).value, value)
    for name, value in (("step_fn2_calc3", ZERO), ("step_fn0_calc2", unused),
                        ("step_fn1_calc2", side)):
        c.bind(e.one("let", name, row).value, value)
    checks = [c.read(fill_guard(e, row, k)) for k in (955, 984, 985, 987, 1008, 1046, 1074, 1438)]
    long = c.read(register(e, row, 186))
    units = c.read(register(e, row, 55))
    c.complete()
    proofs.check("CanBeTaken through the live direction and units", allowed,
                 z.And(*checks, cash == 0, long == z.If(side == 1, 1, 0), units == raw))


def quantity(e, proofs, row):
    # Hit.smallest and Hit.enough are the program's queries. Their
    # division and rounding obligations are in takeover_admission.
    held, asks, small, enough = z.Ints("held asks smallest enough")
    bound = high(small, enough)
    needed = z.If(excess(held, bound) <= small, held, bound)
    qty = least(asks, needed)
    pre = z.And(words(held, asks, small, enough), held > 0, asks > 0, small >= 1,
                z.Or(qty == needed, z.And(small <= qty, small <= (held-qty)/2)))
    c = Cut(("Allowed quantity", row))
    for number, value in ((59, held), (126, small), (154, enough)):
        c.bind(register(e, row, number), value)
    c.bind(e.one("let", "arg0", row).value, asks)
    checks = [c.read(fill_guard(e, row, k)) for k in (1111, 1421, 1568)]
    actual = c.read(register(e, row, 163))
    target = c.read(register(e, row, 161))
    c.complete()
    proofs.check("Allowed instantiates quantity predicates and fee input", pre, z.And(
        *checks, target == needed, actual == qty, 0 < actual, actual <= held))


def payments(e, proofs, row, long):
    # The two margin outputs come from the common post-split position
    # calculations. Use the scalar bounds, rather than ownership of any
    # extra cash, margin credit, or fee. Rebuild *both* final lock words
    # and both cash outputs from the very same guard operands.
    free, T, I, L, M, J, lock, mm, im, t, a, l, b, nominal, share, vault = z.Ints(
        "free T I L M J lock mm im newT initialT newL initialL nominal share vault")
    other, credit = z.Ints("other credit")
    pre = z.And(words(free, T, I, L, M, J, lock, mm, im, t, a, l, b, nominal,
                      share, vault, other, credit),
                T <= I, I <= 7*CAP, L <= M, M <= J, J <= 7*CAP, lock < mm,
                mm <= im, im <= CAP, I+im <= free+T, free+T+L+lock <= vault,
                share <= lock, t <= a, a <= im, l <= b, b <= im, t <= mm, l <= mm)
    fee = least(nominal, share)
    c = Cut(("payments", row, long))
    for key, old in zip(HEADERS, (free, T, T, I, ZERO, L+lock, M+mm, J+im), strict=True):
        c.bind(e.one("set", "st_"+key, row).before, old)
    c.bind(e.get("set", "st_other", row)[-1].before, other)
    for k, value in ((32, ZERO), (33, ZERO), (34, ZERO), (39, mm), (40, im), (41, lock)):
        c.bind(e.one("let", "step_read_"+str(k), row).value, value)
    # Settlement and payable are zero on the up-to-date hit. The
    # retained lock is the same debit proved by the fee guard below.
    retained = lock-fee
    for k, value in ((175, nominal), (181, share), (186, z.IntVal(int(long))),
                     (282, ZERO), (334, ZERO),
                     (370, ZERO if long else retained), (371, retained if long else ZERO),
                     (448, ZERO), (461, ZERO), (462, ZERO),
                     (578, t if long else l), (588, a if long else b),
                     (618, l if long else t), (628, b if long else a), (746, credit)):
        c.bind(register(e, row, k), value)
    checks = [c.read(fill_guard(e, row, k)) for k in sorted(
        k for k, r in e.guards if r == row and (3263 <= k <= 3353 or k in (3502, 3504, 3517)))]
    paid, net = (c.read(register(e, row, n)) for n in (183, 184))
    cash_t, cash_l = (c.read(e.one("set", "st_cap"+suffix, row).value) for suffix in ("T", "L"))
    lock_t, lock_l = (c.read(e.writes[role][12*row[0]+11].value) for role in ("taker", "loser"))
    c.complete()
    proofs.check("actual purse debits and top-ups "+str(long), pre, z.And(
        *checks, paid == fee, net == retained, cash_t == free+fee-t, lock_t == t,
        lock_l <= l, cash_l+lock_l == retained))


def verify(tag, t, source):
    require(tag == 15 and t.typed and t.group_size == 16 and not t.calls and
            sha256(source.encode()).hexdigest() == PINS[15][1], "15 typed takeover source")
    e = Edges(tag, t)
    proofs = Proofs()
    visits(e)
    for i in range(16):
        scan(e, proofs, (i,))
    singleton(e, proofs)
    for i in range(16):
        row = (i,)
        trigger(e, proofs, row)
        quantity(e, proofs, row)
        for long in (False, True):
            payments(e, proofs, row, long)
    return dict(selector=15, targets=["TakeoverText.Works"], source_sha256=PINS[15][1],
                scope=__doc__, dependencies=["decoded records and lookup",
                "scalar settlement, conversion and post-split margin lemmas"],
                formal_equivalence=False)
