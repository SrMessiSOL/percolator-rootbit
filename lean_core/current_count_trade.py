"""Never.CountsAreExact, Exact.Counted for successful 11/15/23 fills.

Assume Sane rows, Counted beforehand, distinct fixed roles, correct ABI,
ordered traversal, stable market keys and IDs, correct bounded tail access,
and unchanged unvisited rows. The matcher preserves all counted data.
Use the closing and side-change bounds of current_market_limits. These
require the incoming heldIn inequalities and exact rounded conversions.
Check the deltas of rawBasisLong, rawBasisShort and activeLegs. Contract
open interest is not what Exact.Counted sums. Conversion correctness,
resolved-market Covered, enumeration of all portfolios, history, loader,
compiler and CPI execution lie outside this local step.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_trading import block, chunk, observe
from source_offer import PINS, shape
from source_walk import layout


def indicator(units):
    return z.If(units==0,0,1)


def finish(tag,lines,i,role):
    # The only post-fill store capable of changing a counted row is a
    # full wipe. Check its actual predicate even for arbitrary lock/gain.
    n = 1+9*i if tag==15 else 9+16*i
    pos = f"finish{i}pos"
    require(f"let {pos}:u64 = (finish{i}index1 - 1) * 96" in lines and
            f"let finishcalc{n+2}:u64 = load64({role}, 184 + {pos})" in lines and
            f"let finishcalc{n+3}:u64 = load64({role}, 200 + {pos})" in lines,
            "finish basis read")
    test = n+4 if tag==15 else n+10
    at = lines.index(f"var finishcalc{test}:u64 = 0")
    body = [s.replace("finishcalc","calc") for s in lines[at:at+14]]
    lock,basis,gain = z.Ints("lock basis gain")
    check = block(body,{(n if tag==15 else n+9):lock,n+2:basis,n+3:gain})
    prove(f"Exact {tag} finish {role}",words(lock,basis,gain),
          z.And(check.ok,*check.flags,(check[test+4]==1)==z.And(lock==0,basis==0,gain==0)))
    at += 14
    if tag!=15:
        require(lines[at]==f"store64(tail({role}), {pos} + 88, finishcalc{n+9})",
                "finish lock store")
        at += 1
    require(lines[at:at+5]==[f"if finishcalc{test+4} == 1",f"for finish{i}clear in 0..12",
            f"store64(tail({role}), {pos} + finish{i}clear * 8, 0)","done","end"],
            "finish clear")


def row(project,tag,lines,i,role,output):
    # The table scan in shape checks the chosen index, ID and key.
    read = (28 if tag==15 else 25)+7*i
    require(f"let step_tail_{i}:u64 = place{i} * 96" in lines and
            f"let step_row_{i}:u64 = 136 + step_tail_{i}" in lines and
            f"let step_read_{read}:u64 = load64({role}, step_row_{i} + 0)" in lines and
            f"let step_read_{read+1}:u64 = load64({role}, step_row_{i} + 48)" in lines,
            "position reads")
    header,basis = z.Ints("header basis")
    side = header/256%256
    func = f"step_fn{i}_calc"
    start = lines.index(f"let {func}1:u64 = step_read_{read} / 256")
    decode = block([s.replace(func,"calc") for s in lines[start:start+14]],
                   {f"step_read_{read}":header,f"step_read_{read+1}":basis})
    valid = z.And(words(header,basis),side<=2,(side==0)==(basis==0),
                  z.Implies(header%256==0,basis==0))
    prove(f"Exact {tag} decoded {role}",valid,z.And(decode.ok,
          decode[5]==z.If(side==1,basis,0),decode[8]==z.If(side==2,basis,0),
          indicator(decode[5]+decode[8])==indicator(side)))

    pack = f"step_fn{i+4}_calc"
    stores = [s for s in lines if s.startswith(f"store64(tail({role}), ")]
    require(len(stores)==(13 if tag==15 else 14) and stores[5:7]==[
        f"store64(tail({role}), step_tail_{i} + 0, {pack}5)",
        f"store64(tail({role}), step_tail_{i} + 48, {pack}6)"] and
        all(s.startswith(f"store64(tail({role}), step_tail_{i} + {offset}, ")
            for s,offset in zip(stores[7:12],range(56,96,8),strict=True)), "position stores")
    start = lines.index(f"var {pack}2:u64 = 0")
    long,short = z.Ints("row_long row_short")
    p = block([s.replace(pack,"calc") for s in lines[start:start+24]],
              {output:long,output+1:short})
    domain = z.And(words(long,short),z.Or(long==0,short==0))
    after = p[5]/256%256
    prove(f"Exact {tag} packed {role}",domain,z.And(p.ok,p[5]%256==1,after<=2,(after==0)==(p[6]==0),
          z.If(after==1,p[6],0)==long,z.If(after==2,p[6],0)==short,
          indicator(after)==indicator(long+short)))
    finish(tag,lines,i,role)
    return observe(project,"count_trade_leg",2,dict(long_units=long,short_units=short),{},
        dict(side=after,basis=p[6],counted=indicator(after)),domain,f"Exact {tag} {role} row")


def pair_counts(a,b,c,d):
    return a+c,b+d,indicator(a+b)+indicator(c+d)


def orientation(tag,lines,buyer,seller,outputs,updated):
    # Both assignments (before calculation and before packing) are a
    # permutation of the two rows, including the case of a reversed trade.
    inputs = ("step_fn0_calc5","step_fn0_calc8","step_fn1_calc5","step_fn1_calc8")
    if tag==11:
        require(outputs==updated,"direct orientation")
        return inputs
    direction = buyer-1
    x = z.Ints("l0 s0 l1 s1")
    flag = z.Int("direction")
    outgoing = (buyer,buyer+1,seller,seller+1)
    packed = (outputs[0],outputs[0]+1,outputs[1],outputs[1]+1)
    local = (updated[0],updated[0]+1,updated[1],updated[1]+1)
    for incoming,target in ((inputs,outgoing),(local,packed)):
        body = chunk(lines,target[0],12)+chunk(lines,target[2],12)
        p = block(body,{direction:flag,**dict(zip(incoming,x,strict=True))})
        before = pair_counts(*x)
        after = pair_counts(*(p[n] for n in target))
        prove(f"Exact {tag} orientation {target[0]}",words(flag,*x),
              z.And(p.ok,*(a==b for a,b in zip(before,after,strict=True))))
    return outgoing


def delta(project,tag,lines,raw,legs,oldkeys):
    # raw and legs are the respective SSA numbering shifts in the
    # conversion and active-count fragments of each pinned lowering.
    before = z.Ints("buyer_l buyer_s seller_l seller_s")
    bl,bs,sl,ss = before
    plus_l,minus_l,plus_s,minus_s = z.Ints("plus_l minus_l plus_s minus_s")
    market = z.Ints("market_l market_s market_n")
    env = {**dict(zip(oldkeys,before,strict=True)),
           227+raw:plus_l,231+raw:minus_l,247+raw:plus_s,251+raw:minus_s,
           "step_read_2":market[0],"step_read_5":market[1],"step_read_10":market[2]}
    body = (chunk(lines,76+raw,12)+chunk(lines,234+raw,8)+chunk(lines,254+raw,8)
            +chunk(lines,398+legs,84))
    p = block(body,env)
    # Only the successful raw-unit conversion interface is needed here.
    # A buyer must retire their short before adding long, and vice versa.
    previous = pair_counts(*before)
    domain = z.And(words(*env.values()),z.Or(bl==0,bs==0),z.Or(sl==0,ss==0),
                   *(m>=x for m,x in zip(market,previous,strict=True)),
                   minus_l<=sl,minus_s<=bs,
                   z.Or(plus_l==0,minus_s==bs),z.Or(plus_s==0,minus_l==sl))
    # These two addition guards on raw units and the active count guard
    # are necessary conditions of a successful step.
    successful = z.And(domain,p.ok)
    rows = tuple(p[legs+n] for n in (403,404,408,409))
    new_market = p[235+raw],p[255+raw],p[414+legs]
    new_pair = pair_counts(*rows)
    prove(f"Exact {tag} single side and no modular wrap",successful,
          z.And(rows[0]==bl+plus_l,rows[1]==bs-minus_s,
                rows[2]==sl-minus_l,rows[3]==ss+plus_s,
                z.Or(rows[0]==0,rows[1]==0),z.Or(rows[2]==0,rows[3]==0)))
    prove(f"Exact {tag} counts of untouched portfolios",successful,
          z.And(*(m-x==n-y for m,x,n,y in zip(market,previous,new_market,new_pair,strict=True))))
    from current_sane import residual
    for lane,(m,x,n,y) in enumerate(zip(market,previous,new_market,new_pair,strict=True)):
        residual(f"Exact {tag} {lane}",successful,m,x,n,y)
    suffixes = ("long","short","count")

    def bind(prefix,values):
        return {prefix+k:v for k,v in zip(suffixes,values,strict=True)}

    return observe(project,"count_trade",3,bind("next_",new_pair),
        {**bind("market_",market),**bind("pair_",previous)},
        {**bind("market_",new_market),**bind("pair_",new_pair)},successful,
        f"Exact {tag} raw bases and active positions")


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER,"count trade build")
    contracts,selectors = [],{}
    for tag in (11,15,23):
        key = str(tag)
        item = inventory[key]
        data = (project/item["output"]).read_bytes()
        digest = sha256(data).hexdigest()
        frame = history["selectors"][key]
        require(item["generated"] and digest==PINS[tag][1]==item["source_sha256"]==
                build["bindings"][key]["source"]==frame["source_sha256"],"count trade "+key)
        source = data.decode("ascii")
        shape(tag,source)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        roles = ("taker","loser") if tag==15 else ("bid","ask")
        group = "takeover_books" if tag==15 else "trade_books"
        prefix = f"account {group} remaining group 16 market owned "
        decl, = [s for s in lines if s.startswith(prefix)]
        size,fields = layout(decl,prefix)
        raw,legs,buyer,seller,outputs = {11:(0,0,None,None,(403,408)),
            15:(159,139,187,194,(648,664)),23:(29,29,49,56,(542,558))}[tag]
        writes = {tuple(r) for r in frame["market_write_ranges"]}
        for name,at,read,write in (("rawBasisLong",336,2,235+raw),
                ("rawBasisShort",344,5,255+raw),("activeLegs",352,10,414+legs)):
            require(size==472 and fields[name]==(at,8) and ("market",at,at+8) in writes and
                    lines.count(f"let step_read_{read}:u64 = market.{name}")==1 and
                    [s for s in lines if s.startswith(f"market.{name} = ")]==
                    [f"market.{name} = calc{write}"],"trade counts "+name)
        old = orientation(tag,lines,buyer,seller,outputs,(403+legs,408+legs))
        contracts.append(delta(project,tag,lines,raw,legs,old))
        for i,role in enumerate(roles):
            contracts.append(row(project,tag,lines,i,role,outputs[i]))
        selectors[key] = dict(source_sha256=digest)
    return dict(target="Never.CountsAreExact",scope=__doc__,selectors=selectors,
                contracts=contracts,formal_equivalence=False,history_proved=False)
