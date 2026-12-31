"""Bind the LeanSVM two-table OfferCall combinator to ordinary grouped Rootbit.

This initial adapter accepts the pinned fixed account and table layouts.
Recheck source digests before interpreting a read policy. Calculations, wire
fields, carried state, writes and settlement come from the Lean definitions.
"""
import re
from hashlib import sha256
from port_cli import clean, records, require
from port_records import identifier
from port_offer import emit, inspect_offer, one
from port_offer_views import declaration, namespace, generate as look
from port_compact import lower,compact
from port_offer_step import Step, generate as step
from port_offer_end import generate as finish


def nest(lines,n=1):
    return ["    "*n+s for s in lines]


def first_pass(fragment,layout,parties,order,state):
    inputs={}
    for path,binding in fragment["external_inputs"].items():
        key=path.split(".")[-1]
        inputs[binding]=state[key] if path.startswith("s.") else order.get(key,order.get("value"))
    out=[f"let {k}:u64 = {identifier(v)}" for k,v in inputs.items()]
    loads={v["binding"]:v for v in fragment["view_loads"]}
    for line in fragment["fragment"]:
        if re.fullmatch(r"require idx[01] < 8 else 35",line):
            continue
        found=re.match(r"let (read_\d+):u64 = ",line)
        if found:
            var=found[1]
            ref=loads[var]
            if ref["role"]=="context":
                line=f"let {var}:u64 = {layout.word(ref['offset'])}"
            else:
                j=int(ref["role"][-1])
                line=line.replace(ref["role"]+",",parties[j]+",")
                if ref["base"]:
                    out.extend([f"var {var}:u64 = 0",f"if idx{j} < 8",
                                "    "+line.replace("let ","").replace(":u64",""),"end"])
                    continue
        out.append(line)
    out.extend(f"{state[k]} = {v}" for k,v in fragment["updates"].items())
    return out


def header(shape,types,roles,group,fields,parties,cpi):
    def marker(rec):
        return int.from_bytes(types[rec][0].encode(),"little")
    tag=shape["selector"]
    out=[f"program offer_{tag}","checked integers","input tag:u8"]
    require(len(roles)==shape["fixed"] and len(set(roles))==len(roles) and roles[0]=="dex","role layout")
    arity=shape["table_indices"]
    missing={0,*arity,*shape["signers"]}
    if cpi:
        require(roles[4:]==["matcher_program","context","instructions"],"CPI accounts")
        missing.update([4,5,6])
    require(missing==set(range(len(roles))),"unbound fixed account")
    for i,name in enumerate(roles):
        label="account "+identifier(name)
        if i==0:
            out.append(label+" owned marker:u32 unused:opaque76")
        elif i in arity:
            out.append(label+" mut owned prefix marker:u32 reserved:u32 exchange:pubkey holder:pubkey "
                       "matcher:pubkey cash:u64 locked:u64 mm:u64 im:u64")
        elif i in shape["signers"]:
            out.append(label+" signer")
        else:
            out.append(label+{4:"",5:" mut prefix header:u64 nonce:u64 answers:opaque128",
                               6:' pinned "Sysvar1nstructions1111111111111111111111111"'}[i])
    out.extend([f"account {group} remaining group {shape['capacity']} market owned {fields}",
                f"require wire_len() >= {shape['first']} + len({group}) * {shape['row_bytes']} else 50",
                f"require tag == {tag} else 50",f"require dex.marker == {marker('Dex')} else 32"])
    for j in sorted(arity):
        out.extend([f"require data_len({roles[j]}) == 904 else 32",
                    f"require {roles[j]}.marker == {marker('Portfolio')} else 32"])
    out.extend(f"require {roles[j]}.exchange == dex.key else 32" for j in sorted(arity))
    for party,j in zip(parties,shape["signers"]):
        out.append(f"require {party}.holder == {roles[j]}.key else 51")
    if cpi:
        maker=parties[1]
        out.extend([f"require {maker}.holder != {roles[shape['signers'][0]]}.key else 35",
                    f"require is_zero({maker}, 72, 32) == 0 else 35",
                    f"require {maker}.matcher == context.key else 35",
                    "require context.owner == matcher_program.key else 51","require context.lamports != 0 else 32"])
    return out


def scan(parties,place=False):
    # On the initial pass use an absent-row sentinel and a zero view.
    # On the fill pass reserve the first free slot, keeping occupied rows
    # reserved until finalization. Both lookups use the complete 32-byte key.
    name="place" if place else "idx"
    lines=[f"var {name}{i}:u64 = 8" for i in range(2)]
    if place:
        for i in range(2):
            lines.extend([f"var free{i}:u64 = 8",f"var freebit{i}:u64 = 0",f"var hitbit{i}:u64 = 0"])
        lines.append("var bit:u64 = 1")
    lines+=["for search in 0..8","    let at_row:u64 = 136 + search * 96"]
    for i,account in enumerate(parties):
        lines.append(f"    if load8({account}, at_row) != 0")
        lines.extend([f"        if load64({account}, at_row + 8) == market.number",
                      f"            if {name}{i} == 8",f"                require key_matches({account}, at_row + 16, market) == 1 else 35",
                      f"                {name}{i} = search"])
        if place:
            lines.append(f"                hitbit{i} = bit")
        else:
            lines.append(f"                covered{i} = covered{i} + 1")
        lines+=["            end","        end"]
        if place:
            lines.extend(["    else",f"        if free{i} == 8",f"            free{i} = search",
                          f"            freebit{i} = bit","        end"])
        lines+=["    end"]
    if place:
        lines+=["    bit = bit * 2"]
    lines+=["done"]
    if place:
        for i,account in enumerate(parties):
            lines.extend([f"if place{i} == 8",f"    place{i} = free{i}",f"    hitbit{i} = freebit{i}","end",
                          f"require place{i} < 8 else 35",f"touched{i} = touched{i} + hitbit{i}",
                          f"let offset{i}:u64 = place{i} * 96",
                          f"store64(tail({account}), offset{i} + 8, market.number)"])
            lines.extend(f"store64(tail({account}), offset{i} + {16+8*j}, key_word(market, {j}))" for j in range(4))
    return lines


def generate(handler,dispatcher,schema,constants,parts,profile):
    require(set(profile)=={"family","roles","group","handler","shared","schema"},"invalid profile")
    shared=parts["TradeRecords"]
    for k,text in (("handler",handler),("shared",shared),("schema",schema)):
        require(sha256(text.strip().encode()).hexdigest()==profile[k],"unreviewed "+k+" account policy")
    fixed=(handler,shared,dispatcher,schema,constants)
    shape=inspect_offer(*fixed)
    module=namespace(clean(handler)).split(".")[-1]
    cpi=shape["answer_bytes"]>0
    require(cpi==("wire" in parts) and shape["capacity"]==16 and shape["table_stride"]==96,
            "unsupported table layout")
    sources={module:handler,**{k:v for k,v in parts.items() if k!="wire"}}
    support=[v for k,v in parts.items() if k not in ("TradeRecords","wire")]
    types=records(clean(schema))
    roles,group=profile["roles"],identifier(profile["group"])
    parties=[roles[i] for i in shape["table_indices"]]
    bindings={}
    first=look(*fixed,support,lower,capture=bindings)
    asks=declaration(clean(handler),shape["unresolved"][1])
    start=one(r"(?:start _ slot := |\.nobody \(fun [a_] slot => )⟨([^⟩]+)⟩",asks)[1]
    state={k:"st_"+k for k in bindings["carried"]}
    reads={k:"input_"+k for k in bindings["projections"]}
    columns=dict(capital="cash",totalLockedMm="locked",totalMm="mm",totalIm="im")
    order={k:"leg_"+k for k,_,_ in shape["fields"]}
    current=order.get("value",order)
    size=order.get("qty",order.get("value"))
    matcher=match_legs=call=answers=[]
    if cpi:
        from port_offer_match import match
        matcher,match_legs,call,answers=match(*fixed,parts["wire"],roles,bindings["view"],bindings["positions"][1],
                                              order,state["slot"],support)
    aliases=dict(magic="marker",marketId="number",dex="exchange",reserved="pad")
    layout=Step([handler,shared,*support],constants,clean(schema),lower)
    layout.setup("Market","market",aliases)
    fill=step(*fixed,support,lower,market="market",parties=parties,bases=("place0 * 96","place1 * 96"),
              state=state,order=current,answer=dict(price="quote_price",size="quote_size") if cpi else None,
              aliases=aliases)
    require(layout.layout==fill["market_fields"],"mismatched market layout")
    out=header(shape,types,roles,group,layout.layout,parties,cpi)
    for key,expr in bindings["projections"].items():
        if expr=="← Query.ixLen":
            value="wire_len()"
        elif cpi and expr=="← Query.word 5 (UInt64.ofNat MatcherAnswerAt.number)":
            value="context.nonce"
        elif expr=="0":
            value="0"
        else:
            m=re.fullmatch(r"← Query\.word (\d+) Rec\.Portfolio\.(\w+)Off",expr)
            require(m and int(m[1]) in shape["table_indices"],"unresolved portfolio word")
            value=roles[int(m[1])]+"."+columns[m[2]]
        out.append(f"let {reads[key]}:u64 = {value}")
    for name,expr in zip(state.values(),start.split(", "),strict=True):
        value={"slot":"clock_slot()","0":"0",**{"a."+k:v for k,v in reads.items()}}[expr]
        out.append(f"var {name}:u64 = {value}")
    out+=matcher
    for i in range(2):
        out.extend([f"var used{i}:u64 = 0",f"var covered{i}:u64 = 0",f"var touched{i}:u64 = 0"])
    out+=["for slot_no in 0..8"]
    for i,account in enumerate(parties):
        out.extend([f"    if load8({account}, 136 + slot_no * 96) != 0",f"        used{i} = used{i} + 1","    end"])
    marker=int.from_bytes(types["Market"][0].encode(),"little")
    out+=["done","var last_id:u64 = 0",f"for check_row in 0..len({group})",
          f"    require market.marker == {marker} else 32","    require market.exchange == dex.key else 32",
          "    require market.number > last_id else 35","    last_id = market.number","done"]
    # Coverage must be checked before any financial callback and CPI.
    out+=[f"for locate in 0..len({group})"]+nest(scan(parties))+["done"]
    out+=["require covered0 == used0 else 35","require covered1 == used1 else 35"]
    out+=[f"for market_index in 0..len({group})"]
    out+=nest(emit(shape,"market_index",order))
    out+=nest([line for line in scan(parties) if "covered" not in line])
    out+=nest(first_pass(first,layout,parties,order,state))
    if cpi:
        out+=[f"    if {size} != 0"]+nest(match_legs,2)+["    end"]
    out+=["done",*call,f"for fill_index in 0..len({group})"]
    out+=nest(emit(shape,"fill_index",order))
    out+=[f"    if {size} != 0"]
    out+=nest([*answers,*scan(parties,place=True),*fill["lines"]],2)
    out+=nest([f"{state[k]} = {v}" for k,v in fill["next"].items()],2)
    out+=["    end","done"]
    if cpi:
        out+=["require consumed == offered else 32"]
    out+=finish(sources,constants,schema,module,state,reads,parties,["touched0","touched1"])
    return shape["selector"],"\n".join([*compact(out),"accept",""])
