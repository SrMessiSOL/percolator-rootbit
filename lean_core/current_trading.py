"""Trade.ExactCost for each successful fill and order checks on 11 and 23.

Assume the declared ABI, distinct roles, ordered traversal, stable wire
input, checked loads and stores, the quoted context after the matcher and
the opposing contract counts returned by the position conversions. Observe
the charged contracts, differences, fees, per-fill payments into the running
totals and market reward store. Quotients use the emitted checked u128
expressions. This leaves settlement, the final equity equation across
positions, position conversions, full request contents, matcher execution,
admission of a complete trade, compilation and history open.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from rootbit_observations import observations
from source_offer import PINS, shape
from source_walk import layout
from source_walk_close import Fragment


def block(lines, inputs):
    # The fragment reader records checked guards. Here only acceptance,
    # not the choice among error codes, is an observation.
    body = [re.sub(r" else (32|35|50|103)$", " else 34", line) for line in lines]
    p = Fragment(body,inputs)
    require(not p.stale, "unhandled clock guard")
    return p


def observe(project, name, count, args, before, after, domain, label):
    # Transient scalar outputs have no old account value. Give the
    # observation record arbitrary initial words for these slots.
    key = z.Int(name+"_key")
    initial = {k:before[k] if k in before else z.Int("old_"+k) for k in after}
    return observations(project,name,count,
        {"balances.key":key, **args, **{"balances."+k:v for k,v in initial.items()}},
        {"balances."+k:v for k,v in after.items()}, None,
        z.And(domain,key>=0,key<2**256,words(*initial.values())),label)


def order11(project,lines):
    qty, price, mark, short, long, left, right = z.Ints("qty price mark short long left right")
    prefix = lines.index("require leg_price <= 1000000000000 else 50")
    start = lines.index("var calc27:u64 = 0",prefix)
    end = lines.index("var calc39:u64 = 0",start)
    guard = lines.index("require 0 < leg_qty else 103",end)
    p = block([lines[prefix],*lines[start:end],lines[guard]],
              {"leg_price":price,"leg_qty":qty,"step_read_13":mark,22:short,26:long,
               "leg_buyerOnly":left,"leg_sellerOnly":right})
    domain = z.And(words(qty,price,mark,short,long,left,right),left<256,right<256)
    allowed = z.And(qty>0,price<=10**12,z.Or(left==0,qty<=short),z.Or(right==0,qty<=long))
    prove("TradeOp11 direct price and reduction guards",domain,
          z.And(p.ok==allowed,p[36]==z.If(price==0,mark,price)))
    return observe(project,"direct_fill",2,dict(order_price=price,mark=mark,quantity=qty,
        buyer_only=left,seller_only=right,buyer_short=short,seller_long=long),
        {},dict(effective=p[36]),z.And(domain,p.ok),"TradeOp11 fill")


def answer(project,lines):
    # Exact CPI frame, request number and row order. Row content other
    # than the requested quantity is outside this check.
    require("account context mut prefix header:u64 nonce:u64 answers:opaque128" in lines,
            "context layout")
    start = lines.index("var nonce:u64 = 0")
    require(lines[start:start+5]==["var nonce:u64 = 0",f"if context.nonce != {MAX}",
              "nonce = context.nonce + 1","end","var offered:u64 = 0"],"request number")
    invoke, = [i for i,s in enumerate(lines) if s.startswith("invoke(")]
    payload = ", ".join(f"offer{i}_{j}" for i in range(8) for j in range(6))
    require(lines[invoke-2:invoke+1]==["let head:u64 = 2 + offered * 256","let words:u64 = offered * 6",
        "invoke(owner_program(matcher_program, context, ask.matcher), [write(context), read(ask), "
        "read(instructions)], [u64(head), u64(nonce), prefix_words(words, "+payload+")])"],
        "request header or call frame")
    for i in range(8):
        index = lines.index(f"if offered == {i}")
        require(lines[index+3] == f"offer{i}_2 = leg_qty","quantity order")
    previous, echo, header, cash = z.Ints("previous echo header cash")
    original = [l.replace("context.nonce","previous").replace("nonce","calc1")
                for l in lines[start:start+4]]
    reply = [l.replace("context.nonce","echo").replace("context.header","header")
              .replace("context.lamports","cash").replace("nonce","calc1")
              for l in lines[invoke+1:invoke+4]]
    p = block(original+reply,dict(previous=previous,echo=echo,header=header,cash=cash))
    domain = words(previous,echo,header,cash)
    expected = z.If(previous==MAX,0,previous+1)
    good = z.And(cash>0,header==int.from_bytes(b"MRET","little"),echo==expected)
    prove("TradeOp23 number and reply status",domain,z.And(p[1]==expected,p.ok==good))
    prove("TradeOp23 unchanged reply refused",z.And(domain,echo==previous),z.Not(p.ok))
    for old in (0,MAX):
        prove("TradeOp23 reply number "+str(old),z.And(domain,good,previous==old),p.ok)
    data = dict(header=header,echo=echo)
    return observe(project,"matcher_answer",2,dict(previous=previous),data,data,
                   z.And(domain,p.ok),"TradeOp23 answer")


def quote(project,lines):
    start = lines.index("var calc18:u64 = 0",lines.index("let quote_price:u64 = load64(context, quote_at)"))
    gates = lines.index("var calc27:u64 = 0",start)
    stop = lines.index("var calc47:u64 = 0",gates)
    buys, only, most, limit, size, price, held = z.Ints("buys only most limit size price held")
    requested = lines.index("if leg_qty != 0")
    require(lines[requested+1]=="require leg_limit != 0 else 50","limit absent")
    p = block([lines[requested+1]]+lines[start:start+4]+lines[gates:stop+10],{"leg_buys":buys,"leg_onlyReduce":only,
              "leg_qty":most,"leg_limit":limit,"quote_size":size,"quote_price":price,26:held})
    domain = z.And(words(buys,only,most,limit,size,price,held),buys<256,only<256)
    allowed = z.And(limit!=0,size>0,size<=most,price>0,price<=10**12,
                    z.If(buys!=0,price<=limit,limit<=price),z.Or(only==0,size<=held))
    prove("TradeOp23 quote flag operands",domain,z.And(*p.flags))
    prove("TradeOp23 Asked.each quote guards",domain,
          z.And(p.ok==allowed,p[48]==z.If(buys!=0,1,0)))
    for side in (0,1):
        prove("TradeOp23 partial at limit "+str(side),
              z.And(domain,buys==side,only==1,held==size,price==limit,size<most,allowed),p.ok)
    data = dict(quantity=size,price=price)
    return observe(project,"matcher_quote",4,dict(buys=buys,reduce_only=only,requested=most,
                   bound_price=limit,held=held),data,data,z.And(domain,p.ok),"TradeOp23 quote")


def common(tag, lines):
    """Alpha-rename the two inlined fill calculations to the same operands."""
    def change(m):
        n = int(m[1])
        if tag==23:
            n = {64:36,68:39,72:42}.get(n,n-29 if n>=73 else n)
        return "calc"+str(n)
    start = lines.index("var calc64:u64 = 0" if tag==23 else "var calc36:u64 = 0")
    return [re.sub(r"\bcalc(\d+)\b",change,line).replace("quote_size","quantity")
            .replace("leg_qty","quantity") for line in lines[start:]]


def chunk(lines,n,size):
    start = lines.index(f"var calc{n}:u64 = 0")
    return lines[start:start+size]


def split(project,tag,lines):
    qty, short, long = z.Ints("quantity short long")
    # The two counts are worth(buyer short) and worth(seller long).
    # They can be arbitrary words, including zero and a full close.
    p = block(chunk(lines,44,50)+chunk(lines,215,4)+chunk(lines,218,4)
              +chunk(lines,297,12)+chunk(lines,303,12),{39:short,42:long,"quantity":qty})
    domain = z.And(words(qty,short,long),qty>0)
    closed = least(qty,least(short,long))
    handed = least(qty-closed,z.If(short>long,short,long)-closed)
    opened = qty-closed-handed
    buyer = opened+z.If(closed<long,handed,0)
    seller = opened+z.If(closed<long,0,handed)
    prove(f"Trade {tag} Fill.adds on either side",domain,
          z.And(p.ok,p[47]==closed,p[52]==handed,p[53]==opened,p[298]==buyer,p[304]==seller))
    return observe(project,"trade_split",2,dict(quantity=qty,buyer_short=short,seller_long=long),{},
                   dict(buyer_charge=p[298],seller_charge=p[304]),domain,f"Trade {tag} charged units")


def rounded(lines,n,x,y,scale):
    # Check the exact operands, ceiling bias, divisor, range guard and
    # narrowing. Even the largest admissible word product plus this bias
    # fits in the 128-bit temporary. DivUp is (a*b + scale-1) / scale.
    require(MAX*MAX+scale-1 < 2**128 and scale>0,"wide ceiling bound")
    expect = [f"let calc{n}:u128 = (u128({x}) * u128({y}) + u128({scale} - 1)) / u128({scale})",
              f"require calc{n} <= u128({MAX}) else 34", f"let calc{n+1}:u64 = u64(calc{n})"]
    at = lines.index(expect[0])
    require(lines[at:at+3]==expect,"unexpected rounded leg "+str(n))


def charges(project,tag,lines):
    # Check the mark fallback, direction and absolute price distance,
    # including the modulo branches of the checked generated subtractions.
    price,mark = z.Ints("order_price mark")
    wire = "leg_price" if tag==11 else "quote_price"
    gap = block(chunk(lines,36,6)+chunk(lines,58,4)+chunk(lines,61,4)+chunk(lines,289,30),
                {wire:price,"step_read_13":mark})
    base = z.And(words(price,mark),price<=10**12,mark>0,z.Or(tag==11,price>0))
    effective = z.If(price==0,mark,price)
    prove(f"Trade {tag} effective price and distance",base,z.And(
        gap.ok,gap[36]==effective,gap[58]==z.If(mark<=effective,1,0),
        gap[292]==z.If(mark<=effective,effective-mark,mark-effective)))
    # The difference is rounded once. Each party's fee is rounded twice.
    rounded(lines,293,"quantity","calc292",1_000_000)
    for n,units in ((299,298),(305,304)):
        rounded(lines,n,"calc"+str(units),"step_read_13",1_000_000)
        rounded(lines,n+2,"calc"+str(n+1),"step_read_18",10_000)

    # Universal over all representable results of the five wide operations.
    # Restrict to actual results only for the upstream cost interpretation.
    diff,buyer,seller,reward = z.Ints("difference buyer_fee seller_fee reward")
    end = lines.index("var calc313:u64 = 0")
    p = block(chunk(lines,295,12)+lines[end-8:end],
        {58:gap[58],294:diff,302:buyer,308:seller,"step_read_11":reward})
    domain = z.And(base,words(diff,buyer,seller,reward))
    paid = z.If(mark<=effective,diff,0)
    received = diff-paid
    fits = words(paid+buyer,received+seller,reward+buyer+seller)
    prove(f"Trade {tag} ExactCost per fill",domain,
        z.And(p.ok==fits,z.Implies(p.ok,z.And(p[295]==paid,p[296]==received,
              p[309]==paid+buyer,p[310]==received+seller,p[312]==reward+buyer+seller))))
    require([line for line in lines if line.startswith("market.rewardAccrued = ")] ==
            ["market.rewardAccrued = calc312"],"wrong reward store")
    return observe(project,"trade_cost",4,dict(mark=mark,price=gap[36],difference=diff,
        buyer_fee=buyer,seller_fee=seller),dict(reward=reward),
        dict(reward=p[312],buyer_gets=p[296],buyer_pays=p[309],seller_gets=p[295],seller_pays=p[310]),
        z.And(domain,p.ok),f"Trade {tag} cost and rewards")


def carried(lines,tag):
    # Follow the checked scalar handoff to the next iteration. In a matched
    # trade the taker may sell. Both gains and payments then exchange roles.
    if tag==23:
        buys = z.Int("taker_buys")
        bg,bp,sg,sp = z.Ints("buyer_gets buyer_pays seller_gets seller_pays")
        p = block(chunk(lines,551,12)+chunk(lines,567,12),{48:buys,325:bg,338:bp,324:sg,339:sp})
        domain = z.And(words(bg,bp,sg,sp),z.Or(buys==1,buys==0))
        prove("TradeOp23 taker and maker direction",domain,z.And(p.ok,
            p[551]==z.If(buys==1,bg,sg),p[552]==z.If(buys==1,bp,sp),
            p[567]==z.If(buys==1,sg,bg),p[568]==z.If(buys==1,sp,bp)))
        items = [(551,606),(552,607),(567,614),(568,615)]
    else:
        items = [(296,546),(309,547),(295,554),(310,555)]
    for name,(incoming,outgoing) in zip(("gT","pT","gM","pM"),items,strict=True):
        addition = f"let calc{outgoing}:u64 = st_{name} + calc{incoming}"
        at = lines.index(addition)
        require(lines[at-1]==f"require st_{name} <= {MAX} - calc{incoming} else 34"
                and f"let step_carry_{name}:u64 = calc{outgoing}" in lines[at:]
                and f"st_{name} = step_carry_{name}" in lines[at:], "payment handoff "+name)


def verify(project):
    meta = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(meta,(project/"program.elf").read_bytes())
    require(meta["reference"]==UPSTREAM and meta["compiler"]==CURRENT_COMPILER,"trade build")
    reports = {}
    for tag in (11,23):
        key = str(tag)
        module,pin = PINS[tag]
        row = inventory[key]
        name = module.lower()+".root"
        raw = (project/name).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and row["output"]==name and row["entry"]==module+".entry"
            and digest==pin==row["source_sha256"]==meta["bindings"][key]["source"],"trade binding "+key)
        source = raw.decode("ascii")
        shape(tag,source)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        header, = [s for s in lines if s.startswith("account trade_books ")]
        size,fields = layout(header,"account trade_books remaining group 16 market owned ")
        for n,field,offset in ((11,"rewardAccrued",400),(13,"markPrice",280),(18,"tradeFeeBps",232)):
            require(size==472 and fields[field]==(offset,8) and
                    lines.count(f"let step_read_{n}:u64 = market.{field}")==1,"market read "+field)
        contracts = [order11(project,lines)] if tag==11 else [answer(project,lines),quote(project,lines)]
        shared = common(tag,lines)
        contracts += [split(project,tag,shared),charges(project,tag,shared)]
        carried(lines,tag)
        reports[key] = dict(source_sha256=digest,contracts=contracts)
    return dict(scope=__doc__,selectors=reports,formal_equivalence=False)
