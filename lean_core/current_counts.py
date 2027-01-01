"""Never 9, local non-trade steps of Exact.ExactCounts.

For an arbitrary market, hold the sums over the other rows fixed.
Prove the same change on the selected row and on each of the three
market counters. A flat row contributes no units and no active leg.
For resolved markets also check that 10 and 12 preserve pool and gains.
This is the local arithmetic step, conditional on an exact input state,
valid positions and the decoded visit model. The list of portfolio
keys, execution of other programs and history induction are external.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, TAGS, verify_image
from current_walk import writes
from rootbit_observations import observations
from source_claim import Claim, M, linear, promises
from source_walk import layout
from source_walk_close import Fragment


PINS = {
    2: "3f4f1336efbc8c8aaf86a94c4ea2203d8d48bd182b5a0c6bf51aab448d8219db",
    5: "07ad006ed73ef990d15cde71aeb1b2db90a299db2bb3d6c26ac68a6a9dcf17d8",
    10: "aa2e4a3ac0bba2591d5f07ac25f80de91c025a6e8fe6bc712e2048a8003a0b34",
    12: "5586e3a4fe3d9c9f7a35d40d46f7c4d418f383cdf48f20a3c1adce72e4067765",
    13: "e4befb7af2f3c607d562418a037dc4430e8f5b33d56604c94f084b1347513118",
    14: "747dce08d4970f2ac6ab16e8d334570ef9b7b02ec9ef8d986078527b2723550b",
    16: "5f5f0b52d86440108223ed0892835271537a8ad725f0113c7186c38ca86baafb",
    17: "7241c5b7e59627dc6e5464ca68d1d49ce5cec21be0f9b79173a3adb92c39f9f8",
    19: "62d3fa2933cef8d0dfe23322e347890ff2a7919890531e51456dc43959dc3c22",
    26: "7e1d82841f7176a2c59af625edc3ed9d9a7884f21cef0022d3f647e95a3a10c6",
    27: "dcc3542ac18210543296e4fcc3505ef188fa8f6157e49a17624cc823aee9619e",
}
TRADES = {11,15,23}
ZERO = z.IntVal(0)


def counted(project,tag,domain,old,new,cleared):
    # A cleared position and the retained flat row both have zero weight.
    def weight(row):
        _,_,_,side,units = row
        return (z.If(side==1,units,0),z.If(side==2,units,0),z.If(side==0,0,1))

    def fields(row):
        names = ("long_raw","short_raw","legs","side","units")
        return {"balances."+n:value for n,value in zip(names,row,strict=True)}

    label = "Exact.Counted "+str(tag)
    # The residual sum is the contribution of all untouched rows. No
    # cardinality or machine-width bound is imposed on that sum here.
    rest = z.Ints("other_long other_short other_legs")
    incoming = z.And(*(z.And(r>=0,r+w==x)
        for r,w,x in zip(rest,weight(old),old[:3],strict=True)))
    outgoing = z.And(*(r+w==x for r,w,x in zip(rest,weight(new),new[:3],strict=True)))
    from current_sane import residual
    for lane,(total,part,out,kept) in enumerate(zip(old[:3],weight(old),new[:3],weight(new),strict=True)):
        residual(label+" "+str(lane),domain,total,part,out,kept)
    prove(label+" heldIn step",z.And(domain,incoming),outgoing)
    key = z.Int("market_key")
    return observations(project,"count_market",4,
        {"balances.key":key,"erased":z.If(cleared,1,0),**fields(old)},fields(new),
        None,z.And(domain,key>=0,key<2**256),label)


def section(lines,begin,end):
    i = lines.index(f"var calc{begin}:u64 = 0")
    return lines[i:lines.index(f"var calc{end}:u64 = 0",i+1)]


def resolved_visit(lines,tag):
    # ActiveLegs is zero on resolution. Exactness forces all remaining
    # selected positions to be flat. Use their actual zero raw basis.
    entry,credit,locked,pool,cash,gains,lent,cap,kept,free = z.Ints(
        "entry credit locked pool cash gains lent cap kept free")
    prefix = Fragment(section(lines,23,24)+lines[
        lines.index("var calc24:u64 = 0"):lines.index("let calc26:u64 = market.short_oi")],
        {1:ZERO,3:entry,7:z.IntVal(2),10:z.Int("market_index")})
    prove("resolved index and active flag "+str(tag),
          words(entry,prefix[10]),z.And(prefix.ok,prefix[25]==entry,prefix[23]==0))
    inputs = {2:ZERO,3:entry,4:credit,5:locked,25:entry,32:pool,33:cash,
              34:gains,35:lent,23:ZERO,134:cap,128:kept,"free":free}
    # Skip margin and the unused lending quotient. Every word at those
    # boundaries is allowed. The generated status flag disables advances.
    p = Fragment(section(lines,42,89)+section(lines,135,176),inputs)
    require(not p.flags and not p.stale,"resolved visit flag")
    prove("resolved visit "+str(tag),z.And(words(*inputs.values()),p.ok),
          z.And(p[155]==gains,p[172]==pool,p[175]==0,p[159]==credit))
    require("let calc32:u64 = market.pool" in lines and
            "let calc34:u64 = market.gains" in lines and
            "market.gains = calc155" in lines and
            "let calc7:u64 = u64(market.status)" in lines and
            "if calc7 == 0" in lines,"visit coverage inputs")


def visit(project,source,tag):
    lines = [""]+[s.strip() for s in source.splitlines()]
    require(all(s in lines for s in ("let calc1:u64 = load8(portfolio, base + 1)",
            "let calc2:u64 = load64(portfolio, base + 48)",
            "require key_matches(portfolio, base + 16, market) == 1 else 110",
            "let base:u64 = 136 + offset","let offset:u64 = place * 96")),
            "selected position")
    resolved_visit(lines,tag)
    l,r,n,side,u,unpaid,lock = z.Ints("long_raw short_raw legs side units unpaid lock")
    old = (l,r,n,side,u)
    valid = z.And(words(*old,unpaid,lock),side<=2,z.Implies(side==0,u==0))
    if tag==10:
        i = lines.index("var calc183:u64 = 0")
        j = lines.index("let next_a:u64 = calc174",i)
        p = Fragment(lines[i:j],{1:side,2:u,159:unpaid,182:lock})
        prove("10 clear operands",valid,z.And(*p.flags))
        require("market.pool = calc172" in lines and "if calc189 == 1" in lines and
                "store64(tail(portfolio), offset + calc190 * 8, 0)" in lines,
                "refresh flat position")
        stores = [s for s in lines if s.startswith("store64(tail(portfolio),")]
        require(stores==["store64(tail(portfolio), offset + calc190 * 8, 0)"]+
                [f"store64(tail(portfolio), offset + {at}, calc{n})"
                 for at,n in zip(range(56,96,8),(25,159,109,126,182),strict=True)],
                "refresh retained row frame")
        cleared = p[189]==1
        prove("10 zero contribution",valid,z.And(p.ok,
              z.Implies(cleared,z.And(side==0,u==0))))
        new = (l,r,n,z.If(cleared,0,side),z.If(cleared,0,u))
        return counted(project,tag,valid,old,new,cleared)

    start,dest = writes(lines)
    # Interpret the same generated callback boundaries as current_walk.
    # Only the selected side's raw basis is written.
    require(all(s in lines for s in ("let calc29:u64 = market.short_raw",
            "let calc30:u64 = market.long_raw","let calc41:u64 = market.legs")),
            "close counter reads")
    choose = Fragment(lines[686:690]+lines[737:741],{1:side,29:r,30:l})
    own = choose[31]
    other = z.If(side==1,r,l)
    prove("12 basis selection",valid,z.And(choose.ok,own==z.If(side==1,l,r)))
    missing,status = z.Ints("missing status")
    inputs = {1:side,2:u,7:status,31:own,39:other,41:n,159:unpaid,175:missing,182:lock}
    for k in (11,12,13,18,25,28,37,40,109,126,170,172,173,174,193,248,"spare","walk_slot"):
        inputs[k] = z.Int("close_"+str(k))
    active = Fragment(lines[717:721],{7:status})
    body = lines[1398:1609]+lines[1623:start]
    p = Fragment(body,{**inputs,23:active[23]})
    domain = z.And(valid,words(*inputs.values()),status<256,
                   z.Implies(missing!=0,side!=0),z.Implies(side!=0,status!=2))
    require(len(p.stale)==1,"close oracle guard")
    prove("12 flags",domain,z.And(active.ok,*p.flags))
    success = z.And(domain,p.ok,*p.stale)
    raw = p[dest["raw"]]
    cleared = p[dest["clear"]]==1
    new = (z.If(side==1,raw,l),z.If(side==1,r,raw),p[dest["legs"]],
           z.If(cleared,0,side),z.If(cleared,0,u))
    # The resolved visit above supplies zero missing debt and an unchanged
    # pool at calc172. The close branch cannot turn resolution on or off.
    prove("12 resolved coverage frame",success,z.And(
        (p[dest["status"]]==2)==(status==2),
        z.Implies(status==2,p[dest["pool"]]==inputs[172])))
    return counted(project,tag,success,old,new,cleared)


def clear(project,source):
    # Selector 13 keeps the flat row when a gain is still outstanding.
    # Its packed tagword then loses precisely the byte encoding its side.
    lines = [s.strip() for s in source.splitlines()]
    for s in ("require market.status <= 1 else 101",
              "require key_matches(portfolio, base + 16, market) == 1 else 110",
              "let side:u64 = load8(portfolio, base + 1)",
              "let units:u64 = load64(portfolio, base + 48)",
              "require basis >= units else 34","require market.legs > 0 else 34",
              "market.long_raw = basis - units","market.short_raw = basis - units",
              "market.legs = market.legs - 1","let flat:u64 = tagword - side * 256",
              "store64(tail(portfolio), offset, flat)",
              "store64(tail(portfolio), offset + 48, 0)",
              "store64(tail(portfolio), offset + k * 8, 0)"):
        require(lines.count(s)==1,"Clear "+s)
    _,fields = layout(lines[3],"account market mut owned ")
    require([fields[f] for f in ("long_raw","short_raw","legs")]==[(336,8),(344,8),(352,8)],
            "clear physical counters")
    first = lines.index("var basis:u64 = market.short_raw")
    last = lines.index("require entry == index else 122")
    choose = [s for s in lines[first:last] if not s.startswith(("index = ","contracts = "))]
    start = lines.index("if side == 1",last)
    stop = lines.index("portfolio.capital = portfolio.capital + locked",start)
    stores = [s for s in lines[start:stop] if "_oi = " not in s]
    def names(s):
        return s.replace("market.long_raw","calc1").replace("market.short_raw","calc2").replace(
            "market.legs","calc3")
    l,r,n,side,u,used,high,gain = z.Ints("long_raw short_raw legs side units used high gain")
    codes = [names(s).replace("basis","calc4") for s in choose+stores]
    clear_row = Fragment(codes,{1:l,2:r,3:n,"side":side,"units":u})
    old = (l,r,n,side,u)
    tagword = used+256*side+65536*high
    basis = z.If(side==1,l,r)
    dom = z.And(words(*old,gain),1<=side,side<=2,n>0,u<=basis,
                used>0,used<256,high>=0,high<2**48)
    word = z.If(gain==0,0,tagword-side*256)
    new_side = (word/256)%256
    prove("13 packed flat or erased",dom,z.And(words(tagword,word),new_side==0))
    prove("13 selected-side decrement",dom,z.And(clear_row.ok,clear_row[4]==basis))
    new = (clear_row[1],clear_row[2],clear_row[3],new_side,ZERO)
    return counted(project,13,dom,old,new,z.BoolVal(True))


def claim(project,source):
    p = Claim(source)
    _,effect,product,ratio = promises(p)
    wide,q = z.Ints("claim_wide claim_quotient")
    def affine(expr):
        return linear(z.simplify(z.substitute(expr,(ratio,q),(product,wide))))
    accepted = z.And(*p.domain,0<=wide,wide<=MAX**2,0<=q,q<=MAX**2,affine(p.ok))
    prove("17 erased row was already flat",accepted,z.And(affine(effect["Frame"]),
          p.leg[0,1]!=0,p.leg[1,1]==0,p.leg[48,8]==0,p.leg[16,32]==p.meta[M]["key"]))
    # An absent row contributes zero, as does a present flat one.
    cleared = dict(p.clear)
    old = (*(p.before[M,j,8] for j in (336,344,352)),p.leg[1,1],p.leg[48,8])
    new = (*(p.after[M,j,8] for j in (336,344,352)),
           (affine(cleared[0])/256)%256,affine(cleared[48]))
    return counted(project,17,accepted,old,new,z.BoolVal(True))


def creation_and_close(sources):
    # No pre-existing row references a newly created market key. Closing
    # removes a market from the quantifier rather than resetting it.
    for tag,patterns in (
        (2,("require market.magic == 0 else 33","for word in 0..16",
            "store64(market.empty, word * 8, 0)")),
        (5,("require portfolio.magic == 0 else 33","zero_tail(portfolio)")),
        (16,("require market.long_raw == 0 else 119","require market.short_raw == 0 else 119",
             "require market.legs == 0 else 119","market.status = 2")),
        (26,("require market.active_legs == 0 else 119",
             "close(market, destination, public_refund(market.rent_to))"))):
        lines = [s.strip() for s in sources[tag].splitlines()]
        require(all(lines.count(s)==1 for s in patterns),"creation or retirement "+str(tag))
    for tag in (19,27):
        require("for i in 0..8\n    require load8(portfolio, 136 + i * 96) == 0 else 119\ndone"
                in sources[tag],"only empty portfolio can close")
    _,fields = layout(sources[2].splitlines()[4],"account market signer mut owned ")
    require(fields["empty"]==(320,128),"market zero frame")
    size,_ = layout(sources[5].splitlines()[4],"account portfolio signer mut owned prefix ")
    require(size==72,"new portfolio zeroed from end of prefix")
    row,word = z.Ints("row word")
    prove("5 and 19/27 all eight rows",z.And(0<=row,row<8),
          z.And(136+96*row>=72,136+96*row+96<=904))
    prove("2 all three counters zeroed",z.And(0<=word,word<3),
          z.And(2+word<16,320+(2+word)*8==336+word*8))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    frame = history["selectors"]
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER and
            set(frame)==set(map(str,TAGS)),"count project")
    sources,digests = {},{}
    for tag in TAGS:
        if tag in TRADES:
            continue
        k = str(tag)
        info,row = frame[k],rows[k]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and digest==info["source_sha256"]==
                row["source_sha256"]==build["bindings"][k]["source"],"counter source "+k)
        digests[k] = digest
        if tag in PINS:
            require(digest==PINS[tag],"changed counted handler "+k)
            sources[tag] = raw.decode("ascii")
        touched = lambda name,lo,hi: any(a<hi and b>lo for _,a,b in info[name+"_write_ranges"])
        require(touched("market",336,360)==(tag in (2,12,13)),
                "unexpected raw or legs store "+k)
        require(touched("portfolio",136,904)==(tag in (5,10,12,13,17)),
                "unexpected portfolio tail store "+k)
        require(bool(info["closed"])==(tag in (19,26,27)),"unexpected close "+k)
    creation_and_close(sources)
    contracts = [visit(project,sources[tag],tag) for tag in (10,12)]
    contracts.extend([clear(project,sources[13]),claim(project,sources[17])])
    return dict(target="Never.CountsAreExact / Exact.Counted",scope=__doc__,
                contracts=contracts,source_sha256=digests,formal_equivalence=False,
                assumptions=["Exact input counts and Sane row shapes, flat rows have no units",
                             "Stable market keys and row IDs, disjoint ordered visits, no dangling keys",
                             "Successful callback conversions, missing debt only on directional rows",
                             "Checked primitive and frame semantics, no external change to Core data"],
                excludes=["Trade, matcher and takeover steps (11, 15, 23)",
                          "Resolve.Covered on 16 and 17, reachability and list induction"])
