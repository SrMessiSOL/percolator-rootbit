"""TakeoverText.Works: Hit.gains and the positions of the sole live fill.

TheseAccounts gives each occupied slot a rank in the ordered market list.
Use the route lemma in current_offer_traversal for equality of number,
key and rank. Re-index the exact gain summands using that rank. Absence
is zero and an unpaid flat row still counts. TakerIsReady supplies an
empty slot and CanBeTaken supplies the non-flat loser at the hit.
"""
from hashlib import sha256

import z3 as z
from rb.bounded_paths import read_bytes, write_bytes
from backing_invariants import prove, require, words
from current_offer_state import Edges, same
from source_offer import PINS
from take_join import Cut, Proofs


Z = z.IntVal


def reindex():
    # One row of the sum over slots and passed markets. A market
    # contributes iff active and young. The slot is absent at rank -1.
    n, rank, gain = z.Ints("n rank gain")
    eligible = z.BoolVector("eligible", 16)
    own = z.Bool("eligible_for_slot")
    slots = z.And(1 <= n, n <= 16, -1 <= rank, rank < n, words(gain),
                  *(z.Implies(rank == i, own == eligible[i]) for i in range(16)))
    by_market = z.Sum([z.If(z.And(i < n, rank == i, eligible[i]), gain, 0)
                       for i in range(16)])
    prove("15 slot contributes its eligible gain exactly once", slots,
          by_market == z.If(z.And(rank >= 0, own), gain, 0))
    # All eight positions may have unrelated gains. Checked money
    # sums use saturation later, so exchange the sums over Nat here.
    cell = [z.IntVector("contribution_"+str(j), 16) for j in range(8)]
    rows = z.Sum([z.Sum(a) for a in cell])
    columns = z.Sum([z.Sum([cell[j][i] for j in range(8)]) for i in range(16)])
    prove("15 Hit.gains equals the scan sum before saturation", z.BoolVal(True), rows == columns)


def memory():
    # Between the initial lookup and the unique hit the filter has
    # executed no earlier writes. The five reservations at that hit
    # change only market identity, leaving the seven economic words.
    before, prior, changed = (z.Array(s, z.IntSort(), z.IntSort())
                              for s in ("entry", "prior", "changed"))
    seen = z.Int("seen")
    hit = z.Bool("hit")
    count = seen + z.If(hit, 1, 0)
    prove("15 exact pre-fill memory even behind zero requests",
          z.And(0 <= seen, count <= 1, z.Implies(seen == 0, prior == before)),
          z.And(z.Implies(hit, prior == before),
                z.Implies(count == 0, z.If(hit, changed, prior) == before)), "QF_AUFLIA")
    base, pos, off, value = z.Ints("tail reservation economic value")
    domain = z.And(0 <= base, base <= 672, 8 <= pos, pos <= 40,
                   z.Or(off == 0, z.And(48 <= off, off <= 88)), words(value))
    updated = write_bytes(before, base+pos, value, 8)
    prove("15 five identity stores preserve all economic loads", domain,
          read_bytes(updated, 136+base+off-136, 8) == read_bytes(before, base+off, 8),
          "QF_AUFLIA")


def route(e, proofs, role, h, i):
    row = (i,)
    t = e.trace
    start = t.entry_memory[role]
    writes = e.writes[role][12*i:12*i+12]
    gate = e.one("let", "step_tail_0", row).path
    if i == 0:
        same(writes[0].before, start, "15 initial fill memory")
    e.merged(writes[0].before, [(gate, writes[-1].after)], e.writes[role][12*i+12].before,
             role+" memory before next visit")
    number = t.initial[f"market[{i}].number"]
    busy, match = z.BoolVector("busy", 8), z.BoolVector("match", 8)
    mask = [z.And(b, m) for b, m in zip(busy, match, strict=True)]
    total = z.Sum([z.If(b, 1, 0) for b in mask])
    used = z.Sum([z.If(b, 1, 0) for b in busy])
    # Walk.portfolio has checked each actual byte read and first-hit
    # decision. Keep these eight pairs as the only symbolic inputs.
    scan = e.one("let", "row"+str(h), row).value
    step = e.one("let", "step_tail_"+str(h), row).value
    index = scan.arg(1).arg(0)
    same(scan, Z(136)+index*96, "15 scan address")
    selected = []
    for label, mem, term in (("scan", start, index), ("fill", writes[0].before, step)):
        c = Cut((label, role, row))
        for j in range(8):
            base = Z(136)+Z(j)*96
            c.bind(read_bytes(mem, base-136, 1) != Z(0), busy[j])
            c.bind(read_bytes(mem, base+8-136, 8) == number, match[j])
        selected.append(c.read(term))
        c.complete()
    found, dest = selected
    unique = total <= 1
    proofs.check("same selected rank, before and after reservation", unique, z.And(
        (found == 8) == (total == 0),
        *(z.And((found == j) == mask[j], z.Implies(mask[j], dest == j*96))
          for j in range(8))))
    if role == "taker":
        proofs.check("absent taker gets a zero row", z.And(total == 0, used < 8), z.And(
            z.Or(*(dest == j*96 for j in range(8))),
            *(z.Implies(dest == j*96, z.Not(busy[j])) for j in range(8))))
    else:
        # One column of Hit.gains. No assumption on the slot's side.
        gains = z.IntVector("slot_gain", 8)
        eligible = z.Bool("market_eligible")
        picked = Z(0)
        for j, g in enumerate(gains):
            picked = z.If(found == j, g, picked)
        expected = z.Sum([z.If(z.And(mask[j], eligible), gains[j], 0) for j in range(8)])
        proofs.check("actual lookup includes every eligible loser slot", unique,
                     z.If(z.And(eligible, found < 8), picked, 0) == expected)
        gain = e.one("set", "read_30", row)
        same(e.get("set", "fn2_calc145", row)[0].value, z.If(index < Z(8), gain.value, Z(0)),
             "15 Hit.gains operand on both hit and miss")
    for j in range(5):
        w = writes[j]
        same(w.path, gate, "15 identity activation")
        same(w.offset, step+8*(j+1), "15 identity offset")
        same(w.after, write_bytes(w.before, w.offset, w.value, 8), "15 actual reservation")
        same(w.after, writes[j+1].before, "15 reservation order")
    actual = e.one("let", "step_row_"+str(h), row).value
    same(actual, Z(136)+step, "15 selected economic row")
    for j, off in enumerate((0, 48, 56, 64, 72, 80, 88)):
        old = e.one("set", "read_"+str(20+h*7+j), row)
        fresh = e.one("let", "step_read_"+str(28+h*7+j), row)
        same(old.path, z.And(i < t.length, index < Z(8)), "15 selected scan word")
        same(old.value, read_bytes(start, scan+off-136, 8), "15 old word")
        same(fresh.path, gate, "15 hit read path")
        same(fresh.value, read_bytes(writes[4].after, actual+off-136, 8), "15 hit word")


def verify(tag, t, source):
    require(tag == 15 and t.typed and t.group_size == 16 and not t.calls and
            sha256(source.encode()).hexdigest() == PINS[15][1], "15 decoded row binding")
    reindex()
    memory()
    e, proofs = Edges(tag, t), Proofs()
    for i in range(16):
        for h, name in enumerate(("taker", "loser")):
            route(e, proofs, name, h, i)
    return dict(selector=15, targets=["TakeoverText.Works"], scope=__doc__,
                source_sha256=PINS[tag][1], formal_equivalence=False)
