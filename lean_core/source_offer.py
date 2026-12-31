"""Conditional control lemmas for the generated OfferCall sources.

The reference is the successful traversal in LeanSVM OfferCallRun's
askBody, stepBody and topBody. The hashes pin the entire reviewed text.
The shape checks bind the small control model below to specific statements
in that text. This is a manual decomposition, not a Rootbit interpreter.
"""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import sys

import z3 as z


PINS = {
    11: ("Trade", "85cea14961f5587180644cc4be35ae0e4f1fdc2d63fa71d3884b22d84bdd68ce"),
    15: ("TakeoverProgram", "73f1d6e51a0e5842b4c6270d8960f478b4d13c9c2854756d4e1f03040e1485cd"),
    23: ("TradeWithMatcher", "7fdb26be6d804372cfded9b4ddb33c49cd37169a365852e27414aedcd95bcf99"),
}
ASSUMPTIONS = [
    "Distinct fixed roles and markets, declared ABI, stable keys, IDs, group order and wire bytes.",
    "Correct sequential source semantics, bounds, key_matches and little-endian key_word primitives.",
    "Successful callbacks and, for 23, a successful matcher preserving both tables and all markets.",
]
EXCLUDES = [
    "Callback arithmetic, settlement and economic invariants, account validation and failure precedence.",
    "Matcher behavior, CPI execution, compiler, linked ELF, runtime and rollback.",
    "Equivalence of every handler path or a machine-checked Lean refinement.",
]


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def scan(accounts, fill):
    name = "place" if fill else "idx"
    lines = [f"var {name}{i}:u64 = 8" for i in range(2)]
    if fill:
        lines += ["var free0:u64 = 8", "var free1:u64 = 8"]
    lines += ["for search in 0..8", "let at_row:u64 = 136 + search * 96"]
    for i, account in enumerate(accounts):
        lines += [f"if load8({account}, at_row) != 0",
                  f"if load64({account}, at_row + 8) == market.number",
                  f"if {name}{i} == 8",
                  f"require key_matches({account}, at_row + 16, market) == 1 else 35",
                  f"{name}{i} = search"]
        if not fill:
            lines += [f"covered{i} = covered{i} + 1"]
        lines += ["end", "end"]
        if fill:
            lines += ["else", f"if free{i} == 8", f"free{i} = search", "end"]
        lines += ["end"]
    lines += ["done"]
    if fill:
        for i, account in enumerate(accounts):
            lines += [f"if place{i} == 8", f"place{i} = free{i}", "end",
                      f"require place{i} < 8 else 35",
                      f"touched{i} = touched{i} + weight * (place{i} + 1)",
                      f"let offset{i}:u64 = place{i} * 96",
                      f"store64(tail({account}), offset{i} + 8, market.number)"]
            lines += [f"store64(tail({account}), offset{i} + {16+8*j}, key_word(market, {j}))"
                      for j in range(4)]
    return lines


def shape(tag, text):
    accounts = ("taker", "loser") if tag == 15 else ("bid", "ask")
    group, stride = ("takeover_books", 8) if tag == 15 else ("trade_books", 18)
    size = "leg_value" if tag == 15 else "leg_qty"
    lines = [line.strip() for line in text.splitlines()]
    cursor = 0

    def expect(*block, seek=False):
        nonlocal cursor
        if seek:
            check(block[0] in lines[cursor:], "missing " + block[0])
            cursor = lines.index(block[0], cursor)
        for expected in block:
            check(cursor < len(lines) and lines[cursor] == expected, f"{tag} line {cursor+1}: {expected}")
            cursor += 1

    def wire(index):
        base = f"1 + {index} * {stride}"
        if tag == 15:
            return [f"let leg_value:u64 = wire64({base})"]
        a, b, c = ("buyerOnly", "sellerOnly", "price") if tag == 11 else ("onlyReduce", "buys", "limit")
        return [f"let leg_{a}:u64 = wire8({base})", f"let leg_{b}:u64 = wire8({base} + 1)",
                f"let leg_qty:u64 = wire64({base} + 2)", f"let leg_{c}:u64 = wire64({base} + 10)"]

    expect(f"program offer_{tag}", "checked integers", "input tag:u8")
    for a in accounts:
        check(f"account {a} mut owned prefix marker:u32 reserved:u32 exchange:pubkey holder:pubkey "
              "matcher:pubkey cash:u64 locked:u64 mm:u64 im:u64" in lines, "136-byte portfolio prefix")
        check(f"require data_len({a}) == 904 else 32" in lines, "portfolio bounds")
    check(any(s.startswith(f"account {group} remaining group 16 market owned marker:u32 status:u8 "
                           "pad:u8 maxFrontBps:u16 number:u64 exchange:pubkey ") for s in lines), "group ABI")
    expect(f"require tag == {tag} else 50", seek=True)
    expect(f"require wire_len() >= 1 + len({group}) * {stride} else 50", seek=True)
    expect("var offered:u64 = 0", seek=True)
    expect("var weight:u64 = 1", seek=True)
    for i in range(2):
        expect(f"var used{i}:u64 = 0", f"var covered{i}:u64 = 0", f"var touched{i}:u64 = 0")
    expect("for slot_no in 0..8")
    for i, account in enumerate(accounts):
        expect(f"if load8({account}, 136 + slot_no * 96) != 0", f"used{i} = used{i} + 1", "end")
    expect("done", "var last_id:u64 = 0", f"for market_index in 0..len({group})",
           "require market.marker == 1347701581 else 32", "require market.exchange == dex.key else 32",
           "require market.number > last_id else 35", "last_id = market.number",
           *wire("market_index"), *scan(accounts, False))
    expect(f"if {size} != 0", seek=True)
    expect("require offered < 8 else 35", seek=tag == 23)
    expect("offered = offered + 1", "end", "done", "require covered0 == used0 else 35",
           "require covered1 == used1 else 35", seek=tag == 23)
    if tag == 23:
        expect("let head:u64 = 2 + offered * 256", "let words:u64 = offered * 6")
        check(lines[cursor].startswith("invoke(owner_program(matcher_program, context, ask.matcher), "
                                       "[write(context), read(ask), read(instructions)], "), "matcher frame")
        expect("var consumed:u64 = 0", seek=True)
    expect(f"for fill_index in 0..len({group})", *wire("fill_index"), f"if {size} != 0")
    if tag == 23:
        expect("require consumed < offered else 32", "let quote_at:u64 = 16 + consumed * 16",
               "let quote_price:u64 = load64(context, quote_at)",
               "let quote_size:u64 = load64(context, quote_at + 8)", "consumed = consumed + 1")
    expect(*scan(accounts, True))
    for i in range(2):
        expect(f"require place{i} < 8 else 35", f"let step_tail_{i}:u64 = place{i} * 96",
               f"require step_tail_{i} <= 672 else 35", f"require step_tail_{i} % 96 == 0 else 35",
               f"let step_row_{i}:u64 = 136 + step_tail_{i}")
    # Position.words writes 1 + side * 256 to the first word. Thus even a
    # zero-sized result remains reserved until top-up can clear the row.
    for i in range(2):
        fn = f"step_fn{4+i}_calc"
        expect(f"var {fn}2:u64 = 0", seek=True)
        check(re.fullmatch(r"if step_fn2_calc\d+ != 0", lines[cursor]), "short side")
        cursor += 1
        expect(f"{fn}2 = 512", "else", f"{fn}2 = 0", "end", f"var {fn}4:u64 = 0")
        check(re.fullmatch(r"if step_fn2_calc\d+ != 0", lines[cursor]), "long side")
        cursor += 1
        expect(f"{fn}4 = 256", "else", f"{fn}4 = {fn}2", "end", f"var {fn}5:u64 = 0",
               f"if 1 <= 18446744073709551615 - {fn}4", f"{fn}5 = 1 + {fn}4", "else",
               f"{fn}5 = 1 - (18446744073709551615 - {fn}4) - 1", "end")
    for i, a in enumerate(accounts):
        expect(f"store64(tail({a}), step_tail_{i} + 0, step_fn{4+i}_calc5)", seek=i == 0)
        for off in range(48, 96, 8):
            check(lines[cursor].startswith(f"store64(tail({a}), step_tail_{i} + {off}, "), "position frame")
            cursor += 1
    expect("weight = weight * 16", "end", "done", seek=True)
    if tag == 23:
        expect("require consumed == offered else 32")
    expect("var finish0bits:u64 = touched0", "var finish1bits:u64 = touched1", "for finishrow in 0..8", seek=True)
    for i, a in enumerate(accounts):
        p = f"finish{i}"
        expect(f"let {p}index1:u64 = {p}bits % 16", f"if {p}index1 != 0",
               f"require {p}index1 <= 8 else 35", f"let {p}pos:u64 = ({p}index1 - 1) * 96")
        for at in (224, 208, 184, 200):
            check(lines[cursor].endswith(f":u64 = load64({a}, {at} + {p}pos)"), "held view")
            cursor += 1
        expect(f"for {p}clear in 0..12", f"store64(tail({a}), {p}pos + {p}clear * 8, 0)",
               "done", "end", seek=True)
        expect(f"{p}bits = {p}bits / 16", seek=True)
        check(lines[cursor-2] == "end", "unconditional shift")
    expect("done")
    check(sum(s.startswith("store") for s in lines) == (26 if tag == 15 else 28), "unexpected store")
    check(not any(s.startswith("market.number =") for s in lines), "market identity")


def enumerate_search():
    # Quotient by all predicates read by either scan. A bad key on the
    # first ID hit must reject even if a later duplicate has the right key.
    cases = 0
    for rows in product(("free", "other", "hit", "bad"), repeat=8):
        first = free = 8
        for j, status in enumerate(rows):
            if status != "free":
                if status in ("hit", "bad") and first == 8:
                    first = j
            elif free == 8:
                free = j
        hit = next((i for i, x in enumerate(rows) if x in ("hit", "bad")), 8)
        fallback = next((i for i, x in enumerate(rows) if x == "free"), 8)
        check(first == hit and free == fallback, "first ID or first free")
        refusal = first < 8 and rows[first] == "bad"
        place = first if first < 8 else free
        check((refusal or place == 8) == (rows[hit] == "bad" if hit < 8 else "free" not in rows),
              "key or capacity refusal")
        if not refusal and place < 8:
            check(rows[place] == ("hit" if hit < 8 else "free"), "incorrect placement")
        cases += 1
    return cases


def enumerate_groups():
    # Each leg is observed only through size != 0 by this control fragment.
    cases = accepted = 0
    for n in range(17):
        for mask in range(1 << n):
            cases += 1
            offered = 0
            for i in range(n):
                if mask & (1 << i):
                    if offered == 8:
                        break
                    offered += 1
            else:
                accepted += 1
                check(mask.bit_count() <= 8, "request guard")
                consumed = 0
                for i in range(n):
                    if mask & (1 << i):
                        check(consumed == (mask & ((1 << i)-1)).bit_count() < offered, "answer order")
                        check(16 + consumed * 16 + 16 <= 144, "matcher answer bounds")
                        consumed += 1
                check(offered == consumed and 16 + offered * 48 <= 400, "matcher prefix bounds")
                continue
            check(mask.bit_count() > 8, "premature request refusal")
    return {"masks": cases, "within_request_cap": accepted}


def lemmas():
    names = []

    def prove(name, domain, claim, logic="QF_LIA"):
        solver = z.SolverFor(logic)
        solver.set(timeout=1500)
        solver.add(domain)
        check(solver.check() == z.sat, "empty or unknown domain: " + name)
        solver.add(z.Not(claim))
        check(solver.check() == z.unsat, "failed or unknown: " + name)
        names.append(name)

    p, q, a, b, j = z.Ints("p q earlier later key_word")
    slots = z.And(0 <= p, p < 8, 0 <= q, q < 8)
    key = 136 + 96*p + 16 + 8*j
    prove("Four aligned key words fit one row and avoid every other row",
          z.And(slots, p != q, 0 <= j, j < 4),
          z.And(152 <= key, key+8 <= 904, key % 8 == 0, key+8 <= 136+96*p+48,
                z.Or(key+8 <= 136+96*q, key >= 136+96*(q+1))))
    # If both matches were at p, the stable row ID would equal both IDs.
    # In the second pass a previously placed slot cannot be free again:
    # its occupied byte remains one, and only unselected slots may change.
    prove("Strictly increasing IDs cannot match the same occupied slot",
          z.And(slots, 0 < a, a < b, b < 2**64, z.Implies(p == q, a == b)), p != q)
    active, seen = z.IntVector("active", 8), z.IntVector("seen", 8)
    prove("Coverage count is exact for distinct first matches",
          z.And(*(z.And(0 <= x, x <= y, y <= 1) for x, y in zip(seen, active))),
          (z.Sum(seen) == z.Sum(active)) == z.And(*(x == y for x, y in zip(seen, active))))
    side = z.Int("side")
    prove("Filled rows remain reserved until top-up", z.Or(side == 0, side == 256, side == 512),
          z.And(side+1 < 2**64, (side+1) % 256 == 1))
    # One arbitrary side. The source uses the same weight for both, with
    # the taker decoded before the maker on each iteration. All lengths
    # share the same proof, including sequences with repeated indices.
    count = z.BitVec("requests", 4)
    places = [z.BitVec(f"place{i}", 64) for i in range(8)]
    domain = z.And(z.ULE(count, 8), *(z.ULT(x, 8) for x in places))
    packed = z.BitVecVal(0, 64)
    goals = []
    for i, x in enumerate(places):
        term = z.If(z.UGT(count, i), (x+1) * 16**i, z.BitVecVal(0, 64))
        goals.extend([z.ULE(term, 8 * 16**i), z.UGE(packed + term, packed)])
        packed += term
    for i, x in enumerate(places):
        digit = z.URem(packed, 16)
        goals.append(z.If(z.UGT(count, i), z.And(digit != 0, z.ULE(digit, 8), digit-1 == x), digit == 0))
        packed = z.UDiv(packed, 16)
    prove("Up to eight arbitrary ordered places round-trip without carry, overflow or padding visits",
          domain, z.And(*goals, packed == 0), "QF_BV")
    return names


def main(project):
    target = project / "offer-control.json"
    target.unlink(missing_ok=True)
    inventory = json.loads((project / "inventory.json").read_text())["selectors"]
    build = json.loads((project / "build.json").read_text())
    checked = {}
    for tag, (module, digest) in PINS.items():
        row = inventory[str(tag)]
        check(row["entry"] == module+".entry" and row["generated"] is True and not row["linked_only"]
              and row["output"] == module.lower()+".root", "wrong handler")
        raw = (project / row["output"]).read_bytes()
        check(tag in build["generated"] and sha256(raw).hexdigest() == digest == row["source_sha256"]
              == build["bindings"][str(tag)]["source"], "unreviewed or stale source " + module)
        text = raw.decode("utf8")
        shape(tag, text)
        # Exercise the structural checks independently of the file hash.
        for before, after in (("at_row + 16", "at_row + 24"), ("if free0 == 8", "if free0 != 8"),
                              ("covered1 == used1", "covered1 == used0"), ("weight * 16", "weight * 8"),
                              ("finish1bits % 16", "finish0bits % 16")):
            try:
                shape(tag, text.replace(before, after, 1))
            except AssertionError:
                continue
            raise AssertionError("missed mutation: " + before)
        checked[str(tag)] = {"entry": row["entry"], "source_sha256": digest, "mutations_rejected": 5}
    report = dict(scope="conditional OfferCall source control", selectors=checked,
                  assumptions=ASSUMPTIONS, excludes=EXCLUDES, search_cases=enumerate_search(),
                  group_cases=enumerate_groups(), z3_proved=lemmas())
    target.write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")
    print(json.dumps(report))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
