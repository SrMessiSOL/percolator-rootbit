"""Portfolio 10/12 at the generated two-pass source boundary.

Bidirectional stage checks on arbitrary decoded records, including refusals.
Each transition is checked independently on its entire input domain. The
same first-match slot and settlement are reused on both visits. Prefix
lemmas compose the handoffs and the final reduction over eight physical rows.

Assume the one-byte ABI, disjoint owned roles and writable markets, stable
clock, identity and key primitives, and correct typed store semantics. The
wide price-result and contract conversions, wide margin shares, loan ceiling
and threshold are arithmetic cut points. They must return the specified
rounded quantities from the same records on both visits. The model tests
the downstream narrowing and checked additions explicitly. The composed
comparison replays both traversals over shared records, including replacements
and clears before reducing the physical columns. This does not
prove these premises from all histories, the full OneOfThemWorks implication,
error precedence, a single compiled verifier for the whole call, or ELF
behavior. Refusals are compared before any rollback.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_walk import writes
from rootbit_observations import observations
from source_market import fits
import source_walk as walk
from source_walk_close import Fragment

B = MAX + 1
N = z.IntVal
PINS = {
    10: ("refresh.root", "aa2e4a3ac0bba2591d5f07ac25f80de91c025a6e8fe6bc712e2048a8003a0b34"),
    12: ("closeBroken.root", "5586e3a4fe3d9c9f7a35d40d46f7c4d418f383cdf48f20a3c1adce72e4067765"),
}


def bit(test):
    return z.If(test, 1, 0)


def checked(project, name, count, inputs, before, after, domain, accepted, label):
    def fields(values):
        return {"balances."+k: v for k, v in values.items()}
    bindings = {**inputs, "balances.key": N(0), **fields(before)}
    result = observations(project.path, "walk_call_"+name, count,
        bindings, fields(after), None, z.And(domain, accepted), "Portfolio "+label,
        admission=(domain, accepted))
    project.record(name, label, bindings, domain, accepted, after, result)
    return result


def entry(project, tag):
    # walk.parse checks the entire literal prefix, including all eight
    # active bytes, the count test and the five initial assignments.
    wire, dex, link, dex_sol, magic, rent, marker, length, count, cap = z.Ints(
        "wire dex link dex_sol magic rent marker length count capital")
    flags = z.IntVector("occupied", 8)
    occupied = [bit(a != 0) for a in flags]
    domain = z.And(fits(wire, 1), fits(dex, 32), fits(link, 32),
        words(dex_sol, rent, length, cap), fits(marker, 4), fits(magic, 4),
        0 <= count, count <= 253, *(fits(a, 1) for a in flags))
    accepted = z.And(dex_sol != 0, magic == 1480934480, rent != 0, length == 904,
                     marker == 1330398800, wire == tag, link == dex, count == z.Sum(occupied))
    before = dict(capital=cap, free=N(0), debt=N(0), spare=N(0), previous=N(0))
    return checked(project, "entry", 4, dict(tag=wire, opcode=N(tag), exchange=dex,
        linked=link, dex_rent=dex_sol, dex_marker=magic, rent=rent, marker=marker,
        size_bytes=length, count=count, **{f"a{i}": v for i,v in enumerate(occupied)}),
        before, dict(before, free=cap), domain, accepted, str(tag)+" entry and cardinality")


def lookup(project):
    # The source chooses the first match by number, then tests the key.
    # A later duplicate with a good key cannot repair a wrong first key.
    active, number, sought, slot, old, stored, key = z.Ints("active number sought slot old stored key")
    domain = z.And(fits(active, 1), words(number, sought, old), old <= 8, 0 <= slot, slot < 8,
                   fits(stored, 32), fits(key, 32))
    update = z.And(old == 8, active != 0, number == sought)
    iteration = checked(project, "lookup", 1, dict(slot=slot, active=active, number=number,
        sought=sought, leg_key=key), dict(selected=old, stored=stored),
        dict(selected=z.If(update, slot, old), stored=z.If(update, key, stored)),
        domain, z.BoolVal(True), "first-match iteration")
    flags, ids, keys = (z.IntVector(s, 8) for s in ("active", "id", "key"))
    rent, marker, dex, linked, previous, target = z.Ints("rent marker dex linked previous target")
    domain = z.And(words(rent, previous, sought, *ids), fits(marker, 4),
                   *(fits(k, 32) for k in [dex, linked, target, *keys]),
                   *(fits(a, 1) for a in flags))
    selected, chosen = N(8), N(0)
    for i in range(8):
        hit = z.And(selected == 8, flags[i] != 0, ids[i] == sought)
        selected, chosen = z.If(hit, i, selected), z.If(hit, keys[i], chosen)
    header = z.And(rent != 0, marker == 1347701581, linked == dex, sought > previous)
    accepted = z.And(header, selected < 8, chosen == target)
    visit = checked(project, "visit", 2, dict(exchange=dex, linked=linked, rent=rent,
        marker=marker, mid=sought, selected=selected, market_key=target, position_key=chosen),
        dict(previous=previous, offset=N(0)), dict(previous=sought, offset=selected*96),
        domain, accepted, "both visits, key and cursor")
    # Earlier clears only have smaller ids. Partial stores start at byte 56.
    cleared = z.BoolVector("cleared_before", 8)
    same = z.And(*(z.Implies(c, m < sought) for c,m in zip(cleared, ids)))
    for i in range(8):
        prove("Portfolio repeat match "+str(i), z.And(domain, same),
              z.Implies(z.And(flags[i] != 0, ids[i] == sought), z.Not(cleared[i])))
    walk.lookup()
    return [iteration, visit]


def booking(project, lines):
    # Independent rounded rise and fall generalize the two results of
    # the wide delta block. Detect insufficient aggregate gains as well.
    rise, fall, gain, owed, lock = z.Ints("rise fall gain owed locked")
    p = Fragment(lines[216:282] + lines[308:332],
                 {49:rise, 65:fall, 4:gain, 34:owed, 5:lock})
    start = dict(gain=gain, owed=owed, lock=lock, due=N(0), used=N(0))
    prove("Portfolio aggregate gain bound", z.And(words(rise,fall,gain,owed,lock), gain<=owed, p.ok),
          p[86]<=p[78])
    book = checked(project, "book", 2, dict(rise=rise, fall=fall), start,
        dict(gain=p[86], owed=p[78], lock=p[85], due=p[88], used=p[76]),
        words(rise,fall,gain,owed,lock), p.ok, "book gain and loss")
    pool, cross, lent, used = z.Ints("pool cross lent used")
    collect = Fragment(lines[282:308], {32:pool, 33:cross, 35:lent, 76:used})
    repay = checked(project, "collect", 2, dict(amount=used),
        dict(pool=pool, cross=cross, lent=lent),
        dict(pool=collect[83], cross=collect[81], lent=collect[84]),
        words(pool,cross,lent,used), collect.ok, "collect from lock")
    # c133 is the widened quotient before the explicit word guard.
    status, lower, high = z.Ints("status ceiling_low ceiling_high")
    wide = high*B + lower
    require(lines[498] == "let calc133:u128 = u128(calc132) * u128(calc22) / u128(10000)",
            "loan quotient")
    pay = Fragment(lines[476:498] + ["let calc133:u128 = ceiling"] + lines[499:621],
        {81:cross, 83:pool, 84:lent, 86:gain, 78:owed, 23:bit(status==0), "ceiling":wide})
    inputs = z.And(words(pool,cross,lent,gain,owed,high,lower), fits(status,1))
    payout = checked(project, "pay", 3,
        dict(status=status, ceiling=lower, ceiling_high=high),
        dict(pool=pool, cross=cross, lent=lent, gain=gain, owed=owed, paid=N(0)),
        dict(pool=pay[157], cross=pay[154], lent=pay[158], gain=pay[159],
             owed=pay[155], paid=pay[156]), inputs, pay.ok, "payable and loan")
    return [book, repay, payout]


def margins(project, lines):
    # Compare both separate narrowing sites. Even an output that the raw
    # units branch would later zero must first pass all checked operations.
    units, basis, oi, contracts, minimum = z.Ints("units basis oi contracts minimum")
    vh, vl, sh, sl = z.Ints("value_high value_low share_high share_low")
    value, share = vh*B+vl, sh*B+sl
    domain = words(units,basis,oi,contracts,minimum,vh,vl,sh,sl)
    cushion = z.If(basis<=oi, 0, (contracts + 1999999)/2000000)
    reports = []
    for first, v, rate, name in ((346,93,20,"maintenance"),(406,110,19,"initial")):
        require(lines[first] == f"let calc{v}:u128 = (u128(calc92) * u128(calc18) + "
                "u128(1000000 - 1)) / u128(1000000)" and
                lines[first+3] == f"let calc{v+2}:u128 = (u128(calc{v+1}) * u128(calc{rate}) + "
                "u128(10000 - 1)) / u128(10000)", "margin products")
        body = list(lines[first:first+60])
        body[0] = f"let calc{v}:u128 = value_ceil"
        body[3] = f"let calc{v+2}:u128 = share_ceil"
        m = Fragment(body, {2:units, 31:basis, 28:oi, 92:contracts, 21:minimum,
                            "value_ceil":value, "share_ceil":share})
        reports.append(checked(project, "margin", 1, dict(units=units, minimum=minimum,
            value_high=vh, share_high=sh, share=sl, cushion=cushion),
            dict(margin=N(0)), dict(margin=m[v+16]), domain, m.ok, name+" margin"))
    return reports


def first_visit(project, lines):
    left, mm, paid, due, free, debt = z.Ints("left mm paid due free debt")
    p = Fragment(lines[466:476] + lines[621:655],
                 {85:left, 109:mm, 156:paid, 88:due, "free":free, "debt":debt})
    domain = words(left,mm,paid,due,free,debt)
    released = left - least(left,mm)
    prove("Portfolio look handoff", domain, z.And(
        p.ok == (free + released + paid <= MAX), z.Implies(p.ok, z.And(
            p.env["next_a"] == free + released + paid,
            p.env["next_b"] == least(debt+due,MAX), p[128] == least(left,mm)))))
    return checked(project, "look", 2, dict(left=left, margin=mm, paid=paid, due=due),
        dict(free=free, debt=debt, kept=N(0)),
        dict(free=p.env["next_a"], debt=p.env["next_b"], kept=p[128]),
        domain, p.ok, "first visit")


def gate(project, tag, guards):
    domain, ok, allowed, free, total = walk.decision(tag, guards, count_closes=(tag==12))
    prove(f"Portfolio {tag} exact debt boundary", domain, ok == allowed)
    debt = least(total, MAX)
    spare = walk.excess(free,debt) if tag==10 else N(0)
    before = dict(free=free, debt=debt, spare=N(0), previous=N(0))
    walk.sat("Portfolio saturated boundary "+str(tag),domain,
             ok if tag==12 else z.Not(ok), free==MAX, total==MAX+1)
    return checked(project, "gate", 2, dict(tag=N(tag)), before,
                   dict(before, spare=spare), domain, ok, str(tag)+" middle decision")


def second_visit(project, tag, lines):
    delta = 4 if tag==10 else 0
    free, due, spare, kept, mm, pool, cross, lent = z.Ints("free due spare kept mm pool cross lent")
    available = spare if tag==10 else N(0)
    domain = z.And(words(free,due,spare,kept,mm,pool,cross,lent), kept<=mm)
    p = Fragment(lines[1281+delta:1367+delta],
                 {88:due, 128:kept, 109:mm, 154:cross, 157:pool, 158:lent,
                  "free":free, "spare":available})
    paid = least(free,due)
    returned = least(paid,lent)
    extra = least(available,mm-kept)
    prove(f"Portfolio {tag} second handoff", domain, z.And(
        p.ok == z.And(pool+paid-returned<=MAX, cross+returned<=MAX),
        z.Implies(p.ok, z.And(p[174]==free-paid, p[175]==due-paid,
                             p[181]==available-extra, p[182]==kept+extra))))
    return checked(project, "step", 3, dict(due=due, kept=kept, margin=mm),
        dict(free=free, spare=available, missing=N(0), lock=N(0), pool=pool, cross=cross, lent=lent),
        dict(free=p[174], spare=p[181], missing=p[175], lock=p[182],
             pool=p[172], cross=p[170], lent=p[173]), domain, p.ok, str(tag)+" second visit")


def close_visit(project, lines):
    status, side, mark, now, last, age, threshold, lock, unpaid, missing = z.Ints(
        "status side mark now last age threshold lock unpaid missing")
    args = {1:side, 7:status, 11:last, 12:age, 18:mark, 159:unpaid, 175:missing,
            182:lock, 193:threshold, "walk_slot":now}
    valid = z.And(words(*args.values()), fits(status,1), fits(side,1))
    elapsed = walk.excess(now,last)
    trigger = Fragment(lines[1398:1466], args)
    prove("Portfolio 12 attempt flags", valid, z.And(trigger.ok, *trigger.flags,
          z.Implies(z.And(trigger[215]==0,missing==0), status==0)))
    attempt = bit(trigger[215] == 0)
    choice = checked(project, "trigger", 1,
        dict(missing=missing, unpaid=unpaid, locked=lock, threshold=threshold, status=status,
             mark=mark, side=side, age=age, elapsed=elapsed),
        dict(attempt=N(0), thin=N(0)), dict(attempt=attempt, thin=trigger[212]),
        valid, trigger.ok, "12 thin or broke")
    # Generalize the result of the independently verified trigger. Keep
    # the guard with code 106 in admission, including unsuccessful attempts.
    which, units, since, index, had, own, opposite, other, buffer, legs = z.Ints(
        "attempt units since index had own opposite other buffer legs")
    mm, im, cross, pool, lent, free, closed, n = z.Ints("mm im cross pool lent free closed n")
    tail = {2:units, 13:since, 23:bit(status==0), 25:index, 28:had, 31:own, 37:opposite,
            39:other, 40:buffer, 41:legs, 109:mm, 126:im, 170:cross, 172:pool, 173:lent,
            174:free, 215:1-which, 248:closed, "spare":n}
    start, targets = writes(lines)
    f = Fragment(lines[1466:1609] + lines[1623:start], {**args, **tail})
    require(len(f.stale)==1, "oracle guard")
    inputs = z.And(valid, words(*tail.values()), n<8, z.Or(which==0,which==1),
                   z.Implies(z.And(which==1,missing==0),status==0))
    prove("Portfolio 12 closure flag operands", inputs, z.And(*f.flags))
    accepted = z.And(f.ok, f.stale[0])
    out = {k:f[i] for k,i in targets.items() if k not in ("counter", "gains")}
    before = dict(state=status, pool=pool, cross=cross, lent=lent, buffer=buffer, legs=legs, closed=n)
    after = dict(state=out["status"], pool=out["pool"], cross=out["insurance"], lent=out["lent"],
                 buffer=out["buffer"], legs=out["legs"], closed=f.env["next_c"])
    # a) No attempt. b) Thin with an empty buffer and no remaining lock.
    # c) A real close. Only c) increments the counter used by the header.
    goes = z.And(which==1, z.Or(missing!=0, buffer+lock!=0))
    done = z.And(side==0,units==0,unpaid==0,lock==0)
    prove("Portfolio 12 close or fallback", z.And(inputs,accepted), z.And(
        f.env["next_a"]==free, f.env["next_c"]==n+bit(goes),
        out["clear"]==bit(z.Or(goes, done)),
        *(out[k]==z.If(goes,0,v) for k,v in zip(("index","unpaid","mm","im","lock"),
                                                 (index,unpaid,mm,im,lock)))))
    walk.sat("Portfolio 12 stale refusal",inputs,f.ok,z.Not(f.stale[0]),
             which==1,missing>0,status==0,mark>0,now>last+age)
    close = checked(project, "close", 2,
        dict(attempt=which, missing=missing, stake=lock, mark=mark, elapsed=elapsed, age=age,
             had=had, converted=closed, raw=own, units=units), before, after,
        inputs, accepted, "12 close, fallback and stale refusal")
    return [choice, close]


def row_effect(project, tag, lines):
    side, units, index, unpaid, mm, im, lock, gone = z.Ints(
        "side units index unpaid mm im lock gone")
    args = {1:side, 2:units, 159:unpaid, 182:lock}
    if tag == 10:
        clear = Fragment(lines[1371:1390], args)
        out = clear[189]
        require(lines[1390:1397] == [
            "let next_a:u64 = calc174", "let next_c:u64 = calc181",
            "market.pool = calc172", "market.insurance = calc170",
            "market.gains = calc155", "market.lent = calc173", "if calc189 == 1"],
            "refresh handoff")
        require(lines[1401:1406] == [
            f"store64(tail(portfolio), offset + {offset}, calc{n})"
            for offset,n in zip(range(56,96,8), (25,159,109,126,182))], "refresh stores")
    else:
        # Both the survivor and the no-buffer fallback use this predicate.
        # close_visit proves that the other arm increments and clears.
        clear = Fragment(lines[1484:1503], args)
        out = z.If(gone==1, 1, clear[222])
    domain = z.And(words(*args.values(),index,mm,im), fits(side,1),
                   gone>=0, gone<=int(tag==12))
    prove(str(tag)+" clear flags", domain, z.And(clear.ok, *clear.flags))
    base = dict(entry=index, unpaid=unpaid, mm=mm, im=im, lock=lock)
    result = {k:z.If(out==1,0,v) for k,v in base.items()}
    return checked(project, "row", 1, dict(gone=gone, side=side, units=units),
        dict(base, cleared=N(0)), dict(result, cleared=out), domain, clear.ok, str(tag)+" row stores")


def reduction(project, tag, tail):
    stores = {}
    domain, ok, fits_all, same = walk.terminal(tail, count_closes=(tag==12), outputs=stores)
    old, spare = z.Ints("old_bankrupt spare")
    domain = z.And(domain, fits(old,4))
    prove(str(tag)+" terminal acceptance and stores", domain,
          z.And(ok==fits_all, z.Implies(ok,same)))
    args = {f"{name}{i}":v for name,at in (("m",208),("i",216),("l",224))
            for i,v in enumerate(z.IntVector("column_"+str(at),8))}
    initial = {k:N(0) for k in stores}
    initial["bankrupt"] = old
    stores["bankrupt"] = z.If(spare!=0,1,old) if tag==12 else old
    walk.sat(str(tag)+" terminal overflow refusal",domain,z.Not(ok))
    return checked(project, "totals", 3, dict(args, tag=N(tag), spare=spare), initial, stores,
                   domain, ok, str(tag)+" terminal totals and header")


def accounting(project, tag, lines, guards, tail):
    # The callback contracts apply to every prefix. Extend a short walk
    # by zero contributions. The same due and released amounts from a
    # given position are used on both passes in market order.
    capital = z.Int("call_capital")
    released, paid, due, lack = (z.IntVector(k,8) for k in ("released","paid","due","lack"))
    domain = words(capital,*released,*paid,*due,*lack)
    gross = capital + z.Sum(released) + z.Sum(paid)
    debt = z.Sum(due)
    need = z.Sum(lack)
    # Show that checking the final free amount covers each prefix and
    # that the capped accumulator still selects the correct side of a tie.
    free, total, added, credit, charge = z.Ints("prior_free prior_debt added credit charge")
    before = z.And(words(free,added,credit,charge), total>=0)
    prove("Portfolio prefix, including first arithmetic refusal", before, z.And(
        z.And(free+added<=MAX,free+added+credit<=MAX)==(free+added+credit<=MAX),
        least(least(total,MAX)+charge,MAX)==least(total+charge,MAX)))
    # Re-computation uses zero instead of the first-pass free/debt carries.
    # In particular it cannot introduce a new release overflow.
    shift = 4 if tag==10 else 0
    again = Fragment(lines[1261+shift:1281+shift], {160:added,156:credit,88:charge})
    prove(str(tag)+" repeated release", z.And(before,free+added+credit<=MAX),
          z.And(again.ok,again[162]==added+credit,again[165]==charge))

    # Each checked second visit consumes min(remaining,due), then for
    # refresh min(spare,lacks). Both claims hold for every prefix length.
    initial, used, owing = z.Ints("initial used owing")
    old = walk.excess(initial,used)
    prove("Portfolio payment and top-up prefix",
          z.And(words(initial,owing), used>=0), z.And(
          old-least(old,owing)==walk.excess(initial,used+owing),
          owing-least(old,owing)==walk.excess(owing,old)))
    for i in range(9):
        prefix = capital + sum(released[:i]) + sum(paid[:i])
        prove(f"Portfolio {tag} visit {i} out of eight", domain,
              z.And(prefix<=gross, sum(due[:i])<=debt, sum(lack[:i])<=need))

    # Feed exactly these same eight contributions to the generated
    # between-pass guards. Neither sum is assumed to fit in one word.
    _, test, _, x, y = walk.decision(tag, guards, count_closes=(tag==12))
    ok = z.And(gross<=MAX, z.substitute(test,(x,gross),(y,debt)))
    spendable = walk.excess(gross,debt)
    final = walk.excess(spendable,need) if tag==10 else N(0)
    prove(str(tag)+" budget and refusal", domain, z.And(
        ok == z.And(gross<=MAX, z.And(debt<MAX,debt<=gross) if tag==10 else gross<=debt),
        z.Implies(ok,final==walk.excess(spendable,need))))
    walk.sat(str(tag)+" all eight contributions",domain,ok,*(v>0 for v in due))
    walk.sat(str(tag)+" release overflow",domain,gross>MAX,z.Not(ok))
    args = {f"r{i}":v for i,v in enumerate(released)}
    args.update({f"p{i}":v for i,v in enumerate(paid)})
    # Also run the generated post-walk reduction on the resulting physical
    # columns. They are arbitrary here, including nonzero unused slots, so
    # this comparison includes every possible output of the store stages.
    stores = {}
    rows, valid, _, _ = walk.terminal(tail, count_closes=(tag==12), outputs=stores)
    old_flag = z.Int("prior_flag")
    increments = z.IntVector("close_increments",8)
    closed = z.Sum(increments)
    carried = final if tag==10 else closed
    def finish(expr):
        return z.substitute(expr, (z.Int("spare"), carried))
    args.update({f"{name}{i}":v for name,at in (("m",208),("i",216),("l",224))
                 for i,v in enumerate(z.IntVector("column_"+str(at),8))})
    hi, lo, top, low = z.Ints("debt_hi debt_lo need_hi need_lo")
    # Exact unsigned limb decompositions avoid truncating multiword
    # totals. Eight u64 terms fit into two limbs including carry.
    records = z.And(domain, fits(old_flag,4), words(hi,lo,top,low),
                    hi*B+lo==debt, top*B+low==need,
                    *(z.And(c>=0,c<=int(tag==12)) for c in increments))
    # terminal's word constraint on spare is automatic for the counter
    # and for successful budgets. Refused prefixes still need to be in
    # the domain, even if a hypothetical final spare overflows.
    inputs = z.And(records, z.substitute(rows,(z.Int("spare"), N(0))))
    prove(str(tag)+" successful budget has a word handoff", z.And(inputs,ok), finish(rows))
    after = {k:finish(v) for k,v in stores.items()}
    after.update(gross=gross,bankrupt=z.If(closed>0,1,old_flag))
    return checked(project, "budget", 5,
        dict(args, tag=N(tag), debt_hi=hi, debt_lo=lo, need_hi=top, need_lo=low, closed=closed),
        dict(capital=capital, gross=N(0), locked=N(0), mm=N(0), im=N(0), bankrupt=old_flag),
        after, inputs, z.And(ok,finish(valid)), str(tag)+" whole budget and final reduction")


def verify(project, history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build, (project/"program.elf").read_bytes())
    require(build["compiler"]==CURRENT_COMPILER and build["reference"]==UPSTREAM,
            "wrong walk project")
    from walk_call_composition import Builder
    chain = Builder(project)
    selectors, contracts = {}, []
    prefix = common = None
    for tag, (name, pin) in PINS.items():
        key = str(tag)
        row, item = inventory[key], history["selectors"][key]
        raw = (project/name).read_bytes()
        digest = sha256(raw).hexdigest()
        require(tag in build["generated"] and row["generated"] and row["output"]==name and
                digest==pin==row["source_sha256"]==build["bindings"][key]["source"]==
                item["source_sha256"] and not item["external_calls"] and not item["closed"],
                "unbound walk source "+key)
        source = raw.decode("ascii")
        guards, tail = walk.parse(source,tag,count_closes=(tag==12))
        lines = [""] + [s.strip().replace("look_","") for s in source.splitlines()]
        second = 685 if tag==10 else 681
        require(lines[47:627]==lines[second:second+580], "settlement differs on second visit")
        if prefix is None:
            prefix = lines[47:655]
            common = [*lookup(chain), *booking(chain, lines), *margins(chain, lines),
                      first_visit(chain, lines)]
            contracts.extend(common)
        else:
            require(lines[47:655]==prefix, "different initial settlement")
        local = [entry(chain, tag), gate(chain, tag, guards), second_visit(chain, tag, lines)]
        if tag==12:
            local.extend(close_visit(chain, lines))
        local.extend([row_effect(chain,tag,lines), reduction(chain,tag,tail),
                      accounting(chain,tag,lines,guards,tail)])
        selectors[key] = dict(source_sha256=digest, slots=8, passes=2, contracts=common+local,
                              composition=chain.compose(tag))
        contracts.extend(local)
    require(all(item["admission_checked"] for item in contracts), "missing comparison")
    return dict(target="Portfolio.WholePortfolio and two-pass accounting",
                scope=__doc__, selectors=selectors, contracts=contracts,
                arithmetic_premises=["rounded price-result words", "contracts up and down",
                    "wide value, margin, lending and threshold quotients"],
                history_proved=False, formal_equivalence=False)
