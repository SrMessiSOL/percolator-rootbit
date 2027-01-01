"""Never 6, local successful Core cases for an arbitrary portfolio.

Assume valid record layouts, distinct roles, ordered scan, checked stores,
little-endian keys, authentic signer bits and CPI frames, isolation of Core
data, rollback on failure and no external mutation of positions. Unused rows
have zero basis. On takeover assume each fill fits the loser's converted
contracts, conversions preserve zero and closing a bounded quantity consumes
at most the old raw basis. These assumptions exclude malformed records,
proof of the conversion bounds, CPI execution, the general Next relation,
history and executable refinement.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from current_offers import parties
from current_trading import block, observe
from rootbit_observations import observations
from source_offer import PINS


def matcher(project, lines):
    checks = ["require is_zero(ask, 72, 32) == 0 else 35",
              "require ask.matcher == context.key else 35",
              "require context.owner == matcher_program.key else 51"]
    call, = [i for i,s in enumerate(lines) if s.startswith("invoke(")]
    require(all(s in lines[:call] for s in checks) and lines[call].startswith(
        "invoke(owner_program(matcher_program, context, ask.matcher), [write(context), "
        "read(ask), read(instructions)], "), "matcher authority")
    key, ctx, chosen, owner, target = z.Ints("account_key ctx chosen ctx_owner target")
    domain = z.And(*(z.And(v>=0,v<2**256) for v in (key,ctx,chosen,owner,target)),
                   chosen!=0,chosen==ctx,owner==target)
    return observations(project,"growth_matcher",3,{"balances.key":key,"balances.chosen":chosen,
        "context_key":ctx,"context_owner":owner,"called":target,"nonzero":z.If(chosen!=0,1,0)},
        {"balances.chosen":chosen},None,domain,"Never 6 ask matcher consent")


def allocation(lines):
    # Takeover reuses the trade split. The loser is seller on a long and
    # buyer on a short. No contracts may open on the opposite side.
    qty, short, long = z.Ints("qty buyer_short seller_long")
    split = block(lines[1567:1618]+lines[2148:2180]+lines[2226:2250],
                  {163:qty,204:short,208:long})
    for limit, closing, opening in ((long,376,399),(short,397,379)):
        prove("Never 6 takeover allocation "+str(closing),
              z.And(words(qty,short,long),qty>0,qty<=limit),
              z.And(split.ok,split[closing]==qty,split[opening]==0))


def loser(project, lines):
    # The complete selector digest pins these line windows. The fill scan
    # checked by parties/shape writes the same ID and four key words on a
    # hit. The absence of a hit would select an inactive (zero basis) row.
    require(lines[853]=="let step_tail_1:u64 = place1 * 96" and
            lines[856]=="let step_row_1:u64 = 136 + step_tail_1" and
            lines[906:908]==["let step_read_35:u64 = load64(loser, step_row_1 + 0)",
                             "let step_read_36:u64 = load64(loser, step_row_1 + 48)"],
            "loser reads")
    writes = [s for s in lines if s.startswith("store64(tail(loser), ")]
    require(len(writes)==13 and writes[5:7]==[
        "store64(tail(loser), step_tail_1 + 0, step_fn5_calc5)",
        "store64(tail(loser), step_tail_1 + 48, step_fn5_calc6)"] and
        all(s.startswith(f"store64(tail(loser), step_tail_1 + {n}, ")
            for n,s in zip(range(56,96,8),writes[7:-1],strict=True)) and
        lines[3672]=="let finish1pos:u64 = (finish1index1 - 1) * 96" and
        lines[3692:3695]==["for finish1clear in 0..12",
            "store64(tail(loser), finish1pos + finish1clear * 8, 0)","done"],"loser writes")
    calc = [s.replace("step_fn2_calc","calc") for s in lines]
    allocation(calc)
    # Decode, orient, debit, undo the orientation and pack the actual row.
    spans = [(913,927),(1074,1078),(1090,1096),(1437,1438),(1453,1475),(1505,1517),
             (2724,2736),(2752,2764),(3189,3201),(3547,3571)]
    body = [s.replace("step_fn1_calc","calc100").replace("step_fn5_calc","calc500")
            for start,stop in spans for s in calc[start:stop]]
    header, units, tl, ts, add_l, cut_l, add_s, cut_s = z.Ints(
        "header basis taker_long taker_short add_l cut_l add_s cut_s")
    env = {"step_read_35":header,"step_read_36":units,"step_fn0_calc5":tl,
           "step_fn0_calc8":ts,386:add_l,390:cut_l,406:add_s,410:cut_s}
    p = block(body,env)
    side = header/256%256
    domain = z.And(words(*env.values()),z.Implies(header%256==0,units==0),p.ok)
    prove("Never 6 successful fill has a preceding loser position",domain,
          z.And(header%256!=0,units>0,z.Or(side==1,side==2),p[186]==z.If(side==1,1,0)))
    # allocation proves zero opposite opening before raw conversion.
    removed = z.If(side==1,cut_l,cut_s)
    valid = z.And(domain,removed<=units,z.If(side==1,add_s==0,add_l==0))
    for value in (1,2):
        prove("Never 6 live loser side "+str(value),z.And(valid,side==value,removed<units),
              z.And(p[5005]==1+256*value,p[5006]==units-removed))
    return observe(project,"growth_loser",1,dict(removed=removed),dict(side=side,units=units),
        dict(side=p[5005]/256%256,units=p[5006]),valid,"Never 6 loser reduction")


def frame(project,tag,lines,ranges):
    # IR bounds include all possible indices. Resolve the dynamic stores
    # against 8 rows of 96 bytes. Only the first 56 bytes of each row
    # enter Grew. A clear of all twelve words is always harmless.
    key = str(tag)
    tail = {(a,b,c) for a,b,c in ranges if c>136}
    stores = [s for s in lines if s.startswith("store") and "tail(portfolio)" in s]
    header, units = z.Ints("row_header row_units")
    side = header/256%256
    before = dict(side=side,units=units)
    domain = words(header,units)
    zero = z.IntVal(0)

    def check(clear,output,label):
        return observe(project,"growth_frame",1,dict(clear=z.IntVal(clear)),before,output,
                       domain,"Never 6 "+key+" "+label)

    if tag==5:
        require(tail=={("portfolio",72,904)} and not stores and
                lines.count("zero_tail(portfolio)")==1 and
                "require portfolio.magic == 0 else 33" in lines,"new portfolio clear")
        return [check(1,dict(side=zero,units=zero),"new empty row")]
    if tag not in (10,12,13,17):
        require(not tail and not stores,"unexpected leg effect "+key)
        return [check(0,before,"positions unchanged on surviving records")]

    require(tail=={("portfolio",136,904)},"unexpected row range "+key)
    variable = {10:"calc190",12:"calc314",13:"k",17:"j"}[tag]
    loop = lines.index("for "+variable+" in 0..12")
    wipe = "store64(tail(portfolio), offset + "+variable+" * 8, 0)"
    require(lines[loop+1:loop+3]==[wipe,"done"] and stores[0]==wipe,"clear row "+key)
    checks = [check(1,dict(side=zero,units=zero),"whole row cleared")]
    if tag in (10,12):
        require("let offset:u64 = place * 96" in lines and len(stores)==6 and
                all(re.fullmatch(r"store64\(tail\(portfolio\), offset \+ "+str(n)+r", calc\d+\)",s)
                    for n,s in zip(range(56,96,8),stores[1:],strict=True)), "walk fields "+key)
    elif tag==17:
        require(stores==[wipe] and "let offset:u64 = u64(slot) * 96" in lines,"resolved clear")
    else:
        require("offset = j * 96" in lines and "require offset < 768 else 125" in lines and
                "let base:u64 = 136 + offset" in lines and
                "let side:u64 = load8(portfolio, base + 1)" in lines and
                "let tagword:u64 = load64(portfolio, base)" in lines and
                stores[1:]==["store64(tail(portfolio), offset, flat)",
                *(f"store64(tail(portfolio), offset + {n}, 0)" for n in (48,72,80,88))],
                "ClearPosition side and basis")
        at = lines.index("let tagword:u64 = load64(portfolio, base)")
        p = block([lines[at+1]],dict(side=side,tagword=header))
        prove("Never 6 side byte subtraction",domain,p.ok)
        checks.append(check(1,dict(side=p.env["flat"]/256%256,units=zero),"position flattened"))
    checks.append(check(0,before,"unaffected side, key, ID and basis"))
    return checks


def verify(project,history):
    meta = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(meta,(project/"program.elf").read_bytes())
    require(meta["reference"]==history["reference"]==UPSTREAM and
            meta["compiler"]==history["compiler"]==CURRENT_COMPILER,"growth build")
    reports = {}
    for tag in TAGS:
        key = str(tag)
        row = inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        ir = history["selectors"][key]
        require(row["generated"] and digest==row["source_sha256"]==
                meta["bindings"][key]["source"]==ir["source_sha256"],"growth binding "+key)
        source = raw.decode("ascii")
        lines = [s.strip() for s in source.splitlines()]
        ranges = ir["portfolio_write_ranges"]
        if tag in PINS:
            require(digest==PINS[tag][1],"growth offer "+key)
            roles = ("taker","loser") if tag==15 else ("bid","ask")
            require({(a,b,c) for a,b,c in ranges if c>136}=={(r,136,904) for r in roles}
                and all("require "+role+".marker == 1330398800 else 32" in lines for role in roles),
                "growth portfolio roles "+key)
            # Reuse the authority proofs on the actual signed holder(s).
            signed = parties(project,tag,source)
            contracts = [signed["contract"]]
            if tag==11:
                contracts.append(signed["seller_contract"])
            elif tag==23:
                contracts.append(matcher(project,lines))
            else:
                contracts.append(loser(project,lines))
        else:
            contracts = frame(project,tag,lines,ranges)
        reports[key] = dict(source_sha256=digest,contracts=contracts)
    return dict(reference=UPSTREAM,compiler=CURRENT_COMPILER,scope=__doc__,selectors=reports,
                target="Never.PositionsGrowOnlyWithConsent",history_proved=False,
                formal_equivalence=False)
