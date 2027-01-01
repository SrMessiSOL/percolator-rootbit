"""Takeover 15 at the unique requested market. Check needed, qty, the partial
piece guard, directional fill split and TheFee at generated source boundaries.

Assume the sane, up-to-date inputs of Takeover, correct smallest, enough,
held and side conversions, successful checked casts, and correct OI and
unit inputs (including sane side totals). Assume settlement at mark leaves locks
unchanged and has no debt, payout or trade charge. Assume distinct records,
correct lookup and storage, and all other locks unchanged. No proof here of
those callback premises, complete Allowed/Works, post-fill position rounding,
Lean refinement, compilation or execution.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from history_trades import frame
from rootbit_observations import observations
from source_offer import PINS
from source_walk_close import Fragment

ZERO = z.IntVal(0)


def amount(project, lines):
    asked, held, small, enough = z.Ints("asked held smallest enough")
    inputs = {"leg_value": asked, 59: held, 126: small, 154: enough}
    a = Fragment(lines[1369:1421], inputs)
    domain = z.And(words(asked, held, small, enough), held > 0, asked > 0)
    bound = z.If(small >= enough, small, enough)
    left = z.If(held >= bound, held - bound, 0)
    needed = z.If(left <= small, held, bound)
    qty = least(asked, needed)
    allowed = z.Or(qty == needed, z.And(small <= qty, small <= (held - qty)/2))
    prove("Takeover Allowed partial piece and quantity", domain, z.And(
        *a.flags, a.ok == allowed, a[161] == needed, a[163] == qty, qty <= held))
    # Fragment interprets a product of flags by case analysis on its
    # first factor. The flag obligation above holds before admission.
    return observations(project, "takeover_amount", 3,
        {"asked": asked, "held": held, "smallest": small, "enough": enough,
         "balances.key": ZERO, "balances.needed": ZERO, "balances.quantity": ZERO},
        {"balances.needed": a[161], "balances.quantity": a[163]},
        None, domain, "TakeoverWords.needed and qty")


def movement(lines):
    # On the taken side, the loser closes qty and the other participant
    # opens qty. There is no opposite-side leg to net against.
    qty, held = z.Ints("qty held")
    oiL, oiS = z.Ints("oiL oiS")
    for long in (True, False):
        domain = z.And(words(qty, held, oiL, oiS), qty > 0, qty <= held,
                       held <= (oiL if long else oiS))
        a = Fragment(lines[1567:1618] + lines[2148:2180] + lines[2226:2250] +
                     lines[2209:2217] + lines[2279:2287], {
            "read_1": oiL, "read_4": oiS,
            163: qty, 204: ZERO if long else held, 208: held if long else ZERO})
        prove("Takeover split " + ("long" if long else "short"), domain, z.And(
            a.ok, a[213] == 0, a[218] == qty, a[219] == 0,
            a[376] == a[379], a[397] == a[399],
            a[376] == (qty if long else 0), a[397] == (0 if long else qty),
            a[392] == oiL, a[412] == oiS))


def rates(lines):
    # Compare expressions directly as integer syntax trees under the
    # checked wide operations. No nonlinear solver inference of division.
    qty, mark, rate, raw, oi, units, lock = z.Ints(
        "qty mark rate raw oi units lock")
    b = Fragment(lines[1421:1427], {163: qty, "read_13": mark, "read_27": rate})
    nominal = qty * mark / 1_000_000 * rate / 10_000
    require(z.eq(b[175], z.simplify(nominal)), "Takeover notional and fee rate")
    # The fee cap and both sides' close amounts must use the same raw
    # units for full closes and the same upward rounding for partial ones.
    for pos, used, size, basis, contracts, total, out in (
        (1427, 163, 59, 55, 53, 54, 179),
        (2199, 376, 208, 194, "read_1", "read_2", 390),
        (2269, 397, 204, 188, "read_4", "read_5", 410)):
        require(lines[pos+1:pos+4] == [f"if calc{used} == calc{size}",
                f"calc{out} = calc{basis}", "else"] and
                lines[pos+8:pos+10] == [f"calc{out} = calc{out-1}", "end"],
                "Takeover full vs partial conversion")
        part = Fragment(lines[pos+4:pos+8], {used: qty, contracts: oi, total: units})
        require(z.eq(part[out-1], z.simplify((qty*units + (oi-1))/oi)),
                "Takeover partial rounding")
    gone = z.Int("gone")
    cap = Fragment(lines[1437:1441], {"read_41": lock, 179: gone, 55: raw})
    require(z.eq(cap[181], z.simplify(lock * gone / raw)), "Takeover proportional cap")
    # The taken side opens floor(qty * units / oi). The other side
    # opens zero. The uncut shortcut gives the same quotient.
    for pos, used, contracts, total, out in (
        (2180, 379, "read_1", "read_2", 386),
        (2250, 399, "read_4", "read_5", 406)):
        opened = Fragment(lines[pos+13:pos+17], {used: qty, contracts: oi, total: units})
        require(z.eq(opened[out-1], z.simplify(qty*units/oi)), "Takeover opening units")
    # Linear consequences of division with positive denominator. Products
    # are abstract here. qU <= rO follows from qty <= floor(raw*oi/units).
    qU, rO, fO, cO, unit = z.Ints("qtyU rawO floorO ceilO oi")
    premise = z.And(unit > 0, qU >= unit, qU <= rO, fO <= qU, qU < fO + unit,
                    cO - unit < qU, qU <= cO,
                    z.Or(cO <= rO, cO >= rO + unit))
    prove("Takeover opened <= removed <= old units after scaling by OI", premise,
          z.And(fO > 0, fO <= cO, cO <= rO, fO <= rO))
    # The integer quotient is nonnegative and <= lock because its
    # numerator is <= lock * raw and the denominator is positive.
    l, r, g = z.Reals("lock raw gone")
    prove("Takeover proportional cap", z.And(l >= 0, r > 0, g >= 0, g <= r),
          z.And(l*g >= 0, l*g <= l*r), "QF_NRA")


def positions(project, lines):
    raw, prior, gone, added, units = z.Ints("raw prior gone added units")
    dom = z.And(words(raw, prior, gone, added, units), added > 0,
                added <= gone, gone <= raw, raw + prior <= units)
    pack = [s.replace("fn4_calc", "calc8").replace("fn5_calc", "calc9")
            for s in lines[3523:3571]]
    after = {}
    for long in (True, False):
        side = z.IntVal(int(long))
        a = Fragment(lines[1463:1475] + lines[1505:1517] + lines[2724:2736] +
                     lines[2752:2764] + lines[3112:3124] + lines[3189:3201] + pack,
            {186: side, "fn0_calc5": prior if long else ZERO, "fn0_calc8": ZERO if long else prior,
             "fn1_calc5": raw if long else ZERO, "fn1_calc8": ZERO if long else raw,
             386: added if long else ZERO, 390: gone if long else ZERO,
             406: ZERO if long else added, 410: ZERO if long else gone})
        after[long] = (a[96], a[86])
        marker = 257 if long else 513
        prove("Takeover OnlyThisPositionMoves raw units " + str(marker), dom, z.And(
              a.ok, a[96] == raw - gone, a[86] == prior + added,
              a[85] == marker, a[95] == z.If(raw == gone, 1, marker)))
    long_side = z.Bool("long_side")
    loser, taker = (z.If(long_side, x, y) for x, y in zip(after[True], after[False]))
    return observations(project, "takeover_move", 2,
        {"gone": gone, "added": added, "balances.key": ZERO,
         "balances.loser": raw, "balances.taker": prior},
        {"balances.loser": loser, "balances.taker": taker},
        None, dom, "Takeover raw units on either side")


def cash(project, lines, watch=None):
    nominal, share, lockL, lockT, freeL, freeT, side, mmA, mmB = z.Ints(
        "nominal share lockL lockT freeL freeT direction mmA mmB")
    dom = z.And(words(nominal, share, lockL, lockT, freeL, freeT, mmA, mmB),
                z.Or(side == 0, side == 1), share <= lockL)
    # The fee is removed before the legs are mapped to bid/ask.
    debit = Fragment(lines[1441:1453] + lines[1499:1505] + lines[1541:1547],
                     {175: nominal, 181: share, "read_41": lockL, "read_34": lockT, 186: side})
    fee = least(nominal, share)
    prove("Takeover lock debit", dom, z.And(debit.ok, debit[183] == fee,
          debit[184] == lockL - fee))
    # At mark with both portfolios current, the settlement callback
    # presents the two incoming locks to the margin clipping step.
    clip = Fragment(lines[2914:2932] + lines[3058:3076] + lines[3136:3142] +
                    lines[3148:3154] + lines[3160:3166] + lines[3213:3219] +
                    lines[3225:3231] + lines[3237:3243],
                    {186: side, 193: debit[193], 200: debit[200], 370: debit[193],
                     371: debit[200], 578: mmA, 618: mmB})
    prove("Takeover lock releases on both sides", dom, z.And(clip.ok,
          clip[670] + clip[672] + fee == lockL, clip[654] + clip[656] == lockT,
          clip[670] <= clip[668], clip[654] <= clip[652]))
    # Generalize at that cut so both sides and arbitrary margins use the
    # same cash proof. The unsigned input bounds follow from clip.ok.
    keptL, keptT, mmL, mmT = z.Ints("keptL keptT mmL mmT")
    releasedL, releasedT = lockL - fee - keptL, lockT - keptT
    pre = z.And(dom, words(keptL, keptT, mmL, mmT, releasedL, releasedT),
                keptL <= mmL, keptT <= mmT)
    c = Fragment(lines[3262:3264] + lines[3288:3296] + lines[3301:3309] +
                 lines[3333:3341] + lines[3346:3372] + lines[3378:3402] + lines[3408:3414],
                 {183: fee, "st_capL": freeL, "st_capT": freeT, 652: mmT, 654: keptT,
                  655: ZERO, 656: releasedT, 657: ZERO, 658: ZERO, 668: mmL, 670: keptL,
                  671: ZERO, 672: releasedL, 673: ZERO, 674: ZERO})
    domain = z.And(pre, c.ok)
    othersL, othersT = z.Ints("otherLocksL otherLocksT")
    prove("Takeover.TheFee including unchanged locks", domain, z.And(
        c[715] + (othersL + c[717]) + fee == freeL + (othersL + lockL),
        c[721] + (othersT + c[723]) == freeT + (othersT + lockT) + fee))
    if watch is not None:
        from current_lock import clipped
        prove("Takeover lock fill preserves kept units",domain,c[723]>=keptT)
        watch.append(clipped(project,"takeover taker",dom,lockT,ZERO,clip[652],clip[654]))
    return observations(project, "takeover_fee", 4,
        {"nominal": nominal, "share": share, "keepL": keptL, "keepT": keptT,
         "payL": c[714], "payT": c[720], "balances.key": ZERO, "balances.fee": ZERO,
         "balances.freeL": freeL, "balances.freeT": freeT,
         "balances.lockL": lockL, "balances.lockT": lockT},
        {"balances.fee": debit[183], "balances.freeL": c[715], "balances.lockL": c[717],
         "balances.freeT": c[721], "balances.lockT": c[723]},
        None, domain, "Takeover.TheFee")


def verify(project):
    build = json.loads((project/"build.json").read_bytes())
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["15"]
    verify_image(build, (project/"program.elf").read_bytes())
    module, pin = PINS[15]
    name = module.lower() + ".root"
    raw = (project/name).read_bytes()
    digest = sha256(raw).hexdigest()
    require(build["reference"] == UPSTREAM and build["compiler"] == CURRENT_COMPILER
            and row["entry"] == module+".entry" and row["output"] == name
            and 15 in build["generated"] and row["generated"] and not row["linked_only"]
            and digest == pin == row["source_sha256"] == build["bindings"]["15"]["source"],
            "unbound takeover source")
    source = raw.decode("utf8")
    frame(15, source)
    # Collapse only failure codes. Fragment checks success conditions.
    lines = [re.sub(r" else (103|107|108)$", " else 34", s.strip())
             .replace("step_fn2_", "").replace("step_", "") for s in source.splitlines()]
    for index, expected in {
        870: "let read_13:u64 = market.markPrice", 884: "let read_27:u64 = market.liqFeeBps",
        891: "let read_34:u64 = load64(taker, row_0 + 88)",
        912: "let read_41:u64 = load64(loser, row_1 + 88)",
        3571: "let carry_capT:u64 = calc721", 3575: "let carry_capL:u64 = calc715",
        3583: "market.oiLong = calc392", 3585: "market.oiShort = calc412",
        3596: "store64(tail(taker), tail_0 + 0, fn4_calc5)",
        3597: "store64(tail(taker), tail_0 + 48, fn4_calc6)",
        3603: "store64(tail(loser), tail_1 + 0, fn5_calc5)",
        3604: "store64(tail(loser), tail_1 + 48, fn5_calc6)",
        3602: "store64(tail(taker), tail_0 + 88, calc723)",
        3609: "store64(tail(loser), tail_1 + 88, calc717)",
        3610: "st_capT = carry_capT", 3614: "st_capL = carry_capL",
        3625: "var finishstate0:u64 = st_capT", 3629: "var finishstate4:u64 = st_capL",
    }.items():
        require(lines[index] == expected, "Takeover field binding " + str(index))
    movement(lines)
    rates(lines)
    return dict(selector=15, source_sha256=digest, scope=__doc__, formal_equivalence=False,
                contracts=[amount(project, lines), positions(project, lines), cash(project, lines)])
