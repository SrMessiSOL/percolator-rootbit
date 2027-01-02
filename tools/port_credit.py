"""Lower typed classic SPL transfer credits from a family of LeanSVM handlers.

The result is written to the field read. A second packed write may restore
the validated record marker and clear its adjoining u32. The ABI profile
selects exported definitions, names and gap boundaries, never opcode numbers,
storage offsets, call destinations or guards. Unknown terms are refused.
"""
import re

from kernel_cpi import TOKEN
from port_cli import WIDTH, clean, numeric_constant, records, require
from port_records import extent, full, identifier, marked, number


def dispatch_entries(handler, dispatcher, constants):
    """Resolve every local exact wrapper, including several per module."""
    source, program, cs = map(clean, (handler, dispatcher, constants))
    def one(pattern, text):
        found = list(re.finditer(pattern, text, re.M))
        require(len(found)==1, "ambiguous dispatch declaration")
        return found[0]
    namespace = one(r"^namespace ([\w.]+)\s*$", source)[1]
    parent = one(r"^namespace ([\w.]+)\s*$", program)[1]
    require(namespace.startswith(parent+"."), "handler outside dispatcher")
    one(r"^import "+re.escape(namespace)+r"\s*$", program)
    end = one(r"^end "+re.escape(namespace)+r"\s*\Z", source)
    prefix = re.escape(namespace[len(parent)+1:])
    wrappers = list(re.finditer(
        r"^def "+prefix+r"\.(\w+) \(input : Ptr\) : SolanaM Unit :=\s+"
        r"dsl_entry exactly (\w+) LeanSVM\.getClockSlot ([\w.]+) input\s*(?=^def )",program,re.M))
    require(wrappers and len(wrappers)==len(re.findall(r"^def "+prefix+r"\.",program,re.M)),
            "unsupported dispatch wrapper")
    opened = [parent]+[p for line in re.findall(r"^open ([\w. ]+)$",program,re.M) for p in line.split()]
    table = one(r"^def rows : OpcodeRows :=\s*\[([^\]]+)\]\s*(?=^def )",program)[1].strip()
    one(r"^def program \(input : Ptr\) : SolanaM Unit :=\s*"
        r"unroll_entry \(dispatchRows rows Err\.invalidInstructionData input\)\s*(?=^def |^end )",program)
    require(table.startswith("(") and table.endswith(")"), "unsupported dispatch table")
    rows = {}
    for pair in re.split(r"\)\s*,\s*\(",table[1:-1]):
        m = re.fullmatch(r"\s*([\w.]+)\s*,\s*([\w.]+)\s*",pair)
        require(m is not None, "invalid dispatch row")
        code = number(cs,m[1])
        require(0<=code<=255 and code not in rows, "invalid or duplicate opcode")
        rows[code] = m[2]
    result = {}
    for wrapper in wrappers:
        name = namespace+"."+wrapper[1]
        codes = [k for k,v in rows.items() if v==name or any(p+"."+v==name for p in opened)]
        require(len(codes)==1 and wrapper[2] not in result, "missing or ambiguous dispatch entry")
        result[wrapper[2]] = codes[0], number(cs,wrapper[3])
    return source[:end.start()],result


# All binder references are linked with backreferences. The set function,
# query, checked addition, payment and log must observe the same amount.
CREDIT = re.compile(
    r"accounts (?P<group>\w+) := (?P<accounts>\w+(?:, \w+)*) "
    r"structure (?P<seen>\w+) where \((?P<amount>\w+) (?P<held>\w+) : UInt64\) \((?P<precision>\w+) : UInt8\) "
    r"open (?P=group) in @\[inline\] def (?P<payment>\w+) : SplTransferCall \(Fin (?P=group)\.count\) (?P=seen) UInt64 where "
    r"tokProg := (?P<token>\w+) src := (?P<src>\w+) mint := (?P<mint>\w+) dst := (?P<dst>\w+) "
    r"auth := \.signer (?P<signer>\w+) amount := fun (?P<a>\w+) _ => (?P=a)\.(?P=amount) "
    r"decimals := (?P=seen)\.(?P=precision) programs := \.classic "
    r"open (?P=group) in @\[inline\] def (?P<op>\w+) \((?P<tag>\w+) : UInt8\) "
    r"\((?P<spec>\w+) : AccountSpec \(Fin (?P=group)\.count\)\) "
    r"\((?P<link>\w+) : Query \(Fin (?P=group)\.count\) 9 Bool\) "
    r"\((?P<guard>\w+) : Query \(Fin (?P=group)\.count\) 9 Unit\) "
    r"\((?P<value>\w+) : Query \(Fin (?P=group)\.count\) 9 UInt64\) "
    r"\((?P<setter>\w+) : UInt64 → Writes\) \(_ : UInt64\) : "
    r"Handler 1 \(Fin (?P=group)\.count\) 9 (?P=seen) UInt64 where targets := fun _ => (?P<target>\w+) "
    r"specs := \[\((?P=signer), \{ signer := true \}\), \((?P<base>\w+), (?P<record>\w+)\.account \{\}\), "
    r"\((?P=target), (?P=spec)\)\] errAlias := (?P<alias>[\w.]+) read := do "
    r"Query\.check \(← (?P=link)\) (?P<linkerr>[\w.]+) (?P=guard) "
    r"Query\.check \(← same \((?P=record)\.q\.(?P<mintkey>\w+) (?P=base)\) \(\.account (?P=mint)\)\) (?P<minterr>[\w.]+) "
    r"Query\.check \(← same \((?P=record)\.q\.(?P<dstkey>\w+) (?P=base)\) \(\.account (?P=dst)\)\) (?P<dsterr>[\w.]+) "
    r"requireLamports (?P=src) requireLamports (?P=dst) let (?P<arg>\w+) ← arg 1 "
    r"Query\.check \((?P=arg) > 0\) (?P<zeroerr>[\w.]+) "
    r"return ⟨(?P=arg), ← (?P=value), ← (?P=record)\.q\.(?P<scale>\w+) (?P=base)⟩ "
    r"compute := fun (?P<r>\w+) _ => Scalar\.add (?P=r)\.(?P=held) (?P=r)\.(?P=amount) "
    r"fields := fun _ _ _ (?P<sum>\w+) => (?P=setter) (?P=sum) "
    r"event := fun (?P<ev>\w+) _ _ => ⟨(?P=tag)\.toUInt64, (?P=ev)\.(?P=amount), 0, 0, 0⟩ "
    r"after := splAfter (?P=payment) "
)
GUARD = re.compile(
    r"(?P<name>\w+) : Query \(Fin (?P<group>\w+)\.count\) 9 Unit := do "
    r"let (?P<s>\w+) ← (?P<rec>\w+)\.q\.(?P<field>\w+) (?P<goal>\w+) "
    r"Query\.check \((?P=s) == (?P<left>[\w.]+) \|\| (?P=s) == (?P<right>[\w.]+)\) (?P<err>[\w.]+)"
)
INSTANCE = re.compile(
    r"(?P<name>\w+) \((?P<clock>\w+) : UInt64\) : Handler 1 \(Fin (?P<group>\w+)\.count\) 9 (?P<seen>\w+) UInt64 := "
    r"(?P<op>\w+) (?P<tag>[\w.]+) \((?P<rec>\w+)\.account(?P<extended>Of (?:\w+\.)?(?P=rec)\.accountSize)? \{ writable := true \}\) "
    r"\(same \((?P=rec)\.q\.(?P<link>\w+) (?P<goal>\w+)\) \(\.account (?P<base>\w+)\)\) "
    r"(?P<guard>\w+|\(Pure\.pure \(\)\)) \((?P=rec)\.q\.(?P<field>\w+) (?P=goal)\) "
    r"\(fun (?P<x>\w+) => (?P<updates>.+)\) (?P=clock)"
)


def field_update(text,record,value):
    """Recognize a field assignment, optionally followed by a header reset."""
    rec,val = re.escape(record),re.escape(value)
    simple = re.fullmatch(rf"{rec}\.set \[\.(\w+) {val}\]",text)
    if simple:
        return simple[1],None
    pair = full(rf"{rec}\.Put\.writes \(\.(?P<field>\w+) {val}\) "
                rf"\(\.put 0 (?P<word>\w+\.{rec}\.\w+) \.nil\)",text,"paired transfer writes")
    return pair["field"],pair["word"]


def header_reset(schema,types,record,word):
    """Recover the upper half of an exact, little-endian marker write.

    The caller validates the lower u32 before either update, so the only
    changed bytes of a marker widened to UInt64 are the four bytes at +4.
    """
    if word is None:
        return None
    namespace,owner,name = word.split(".")
    scopes = re.findall(r"(?m)^namespace ([\w.]+)\s*$",schema)
    require(owner==record and len(scopes)==1 and scopes[0].split(".")[-1]==namespace,"unknown header namespace")
    marker,_,fields,_ = types[record]
    require(marker and len(fields)>1 and fields[0]==("magic","u32",0)
            and fields[1][1:]==("u32",4),"expected marker and adjacent u32")
    ref = re.escape(record+"."+name)
    definitions = re.findall(r"(?ms)^@\[inline\]\s+def "+ref+
                             r"\s*:\s*UInt64\s*:=\s*(.*?)(?=^@\[|^svm_struct |^def |^end |\Z)",schema)
    require([expr.strip() for expr in definitions]==[record+".marker.toUInt64"],
            "unsupported transfer header word")
    return fields[1][0]


def parse(handler,dispatcher,constants):
    source,entries=dispatch_entries(handler,dispatcher,constants)
    pos=re.search(r"(?m)^accounts\b",source)
    require(pos is not None,"missing accounts declaration")
    for line in source[:pos.start()].splitlines():
        require(not line.strip() or re.fullmatch(
            r"(?:import|namespace|open)\s+[\w. ()]+|set_option autoImplicit false",line.strip()),
            "unsupported module preamble")
    body=" ".join(source[pos.start():].split())
    m=CREDIT.match(body)
    require(m is not None,"unsupported classic transfer credit")
    g=m.groupdict()
    order=g["accounts"].split(", ")
    require(len(set(order))==7 and order==[g[k] for k in ("base","target","signer","src","mint","dst","token")],
            "account order or payment roles changed")
    require(len({g["amount"],g["held"],g["precision"]})==3, "ambiguous amount snapshot")
    suffix=body[m.end():]
    sep="open "+g["group"]+" in @[inline] def "
    require(suffix.startswith(sep), "missing credit instances")
    guards={};variants={}
    for decl in suffix[len(sep):].split(" "+sep):
        guard=GUARD.fullmatch(decl)
        d=guard.groupdict() if guard else full(INSTANCE,decl,"transfer instantiation")
        name=d["name"]
        require(d["group"]==g["group"] and d["goal"]==g["target"] and name not in guards and name not in variants,
                "invalid specialization")
        if guard:
            guards[name]=d
            continue
        require(d["base"]==g["base"] and d["op"]==g["op"] and d["seen"]==g["seen"],"credit template changed")
        write,d["reset"] = field_update(d["updates"],d["rec"],d["x"])
        require(write==d["field"],"inconsistent credit target")
        require(name in entries and entries[name][0]==number(constants,d["tag"]), "dispatch and transfer tag differ")
        if d["guard"]!="(Pure.pure ())":
            require(d["guard"] in guards and guards[d["guard"]]["rec"]==d["rec"],"unrecognized credit guard")
        variants[name]=d
    require(variants.keys()==entries.keys(),"unmatched dispatch entries")
    return g,order,guards,variants,entries


def data_fields(profile, fields, size, used):
    labels, gaps = profile["fields"],profile["gaps"]
    require(set(labels).isdisjoint(gaps) and "magic" not in labels and "magic" not in gaps,
            "ambiguous ABI field map")
    require(used.issubset(labels),"missing required field")
    positions={k:(t,off) for k,t,off in fields}
    require((labels.keys()|gaps.keys()).issubset(positions),"unknown source field")
    require(len({"magic",*labels.values(),*gaps.values()})==len(labels)+len(gaps)+1,"duplicate field name")
    parts=[];cursor=0
    boundaries=[(k,t,off) for k,t,off in fields if k=="magic" or k in labels or k in gaps]
    for i,(k,t,off) in enumerate(boundaries):
        require(cursor==off,"unmapped layout gap")
        if k in gaps:
            end=boundaries[i+1][2] if i+1<len(boundaries) else size
            require(end>off,"empty layout gap")
            parts.append(identifier(gaps[k])+":opaque"+str(end-off));cursor=end
        else:
            parts.append(identifier(labels.get(k,k))+":"+t);cursor+=WIDTH[t]
    require(cursor==size,"incomplete layout")
    return " ".join(parts)


def lower_credit(handler,record_source,constants,profile,dispatcher):
    schema,cs=map(clean,(record_source,constants))
    types=records(schema)
    g,order,guards,variants,entries=parse(handler,dispatcher,cs)
    names=profile["entries"]
    require(isinstance(names,list) and 1<=len(names)<=2 and len(set(names))==len(names)
            and set(names)<=variants.keys(),"invalid credit group")
    selected=[variants[name] for name in names]
    first=selected[0]
    for item in selected:
        require(all(first[k]==item[k] for k in ("rec","extended","link","guard")),"incompatible credit group")
    roles=profile["roles"]
    require(set(order)==roles.keys() and len(set(roles.values()))==len(order), "invalid ABI roles")
    base,target,signer,src,mint,dst,token=[identifier(roles[k]) for k in order]
    errors=profile["errors"]
    require(all(type(v) is int and 0<=v<2**32 for v in errors.values()),"invalid ABI error")
    require(all(entries[k][1]==errors["entry"] for k in names) and number(cs,g["alias"])==errors["alias"],
            "alias or entry failure changed")
    tags=[entries[k][0] for k in names]
    def code(key):return number(cs,g[key])
    def coord(fields,key,kind):
        match=[off for k,t,off in fields if k==key and t==kind]
        require(len(match)==1,"missing or mistyped record field")
        return match[0]
    magic,bad,fields,size=marked(types,g["record"],cs)
    precision=coord(fields,g["scale"],"u8")
    quote=coord(fields,g["mintkey"],"pubkey")
    vault=coord(fields,g["dstkey"],"pubkey")
    stamp,bad_target,stored,total=marked(types,first["rec"],cs)
    if first["extended"]:
        total+=extent(schema,types,cs,first["rec"])[2]
    coord(stored,first["link"],"pubkey")
    used={first["link"]}
    for item in selected:
        coord(stored,item["field"],"u64");used.add(item["field"])
        item["clear"] = header_reset(schema,types,item["rec"],item["reset"])
        if item["clear"]:
            used.add(item["clear"])
    def path(key):return target+"."+identifier(profile["fields"][key])
    conditions=[]
    if first["guard"] in guards:
        guard=guards[first["guard"]]
        field=guard["field"]
        coord(stored,field,"u8");used.add(field)
        codes=sorted(number(cs,guard[k]) for k in ("left","right"))
        require(codes==[0,1], "unsupported status union")
        conditions=[f"require {path(field)} <= 1 else {number(cs,guard['err'])}"]
    layout=data_fields(profile,stored,total,used)
    if len(tags)==1:
        check=[f"require tag == {tags[0]} else {errors['instruction']}"]
    else:
        check=[f"if tag != {tags[0]}",f"    require tag == {tags[1]} else {errors['instruction']}","end"]
    def increment(item,indent=""):
        ref=path(item["field"])
        output=[indent+f"require amount <= 18446744073709551615 - {ref} else {errors['overflow']}",
                indent+f"{ref} = {ref} + amount"]
        if item["clear"]:
            output.append(indent+path(item["clear"])+" = 0")
        return output
    writes=increment(first) if len(selected)==1 else [
        f"if tag == {tags[0]}",*increment(first,"    "),"else",*increment(selected[1],"    "),"end"]
    return "\n".join([
        "program "+identifier(profile["program"]),"checked integers","input tag:u8 amount:u64",
        f"account {base} owned",f"account {target} mut owned {layout}",f"account {signer} signer",
        f"account {src} mut",f"account {mint}",f"account {dst} mut",f'callee {token} "{TOKEN}"',
        *check,
        f"require {base}.lamports != 0 else {errors['rent']}",
        f"require data_len({base}) == {size} else {errors['size']}",
        f"require load32({base}, 0) == {magic} else {bad}",
        f"let decimals:u8 = u8(load8({base}, {precision}))",
        f"require {target}.lamports != 0 else {errors['rent']}",
        f"require {target}.magic == {stamp} else {bad_target}",
        f"require {path(first['link'])} == {base}.key else {code('linkerr')}",*conditions,
        f"require key_matches({base}, {quote}, {mint}) == 1 else {code('minterr')}",
        f"require key_matches({base}, {vault}, {dst}) == 1 else {code('dsterr')}",
        f"require {src}.lamports != 0 else {errors['rent']}",f"require {dst}.lamports != 0 else {errors['rent']}",
        f"require amount > 0 else {code('zeroerr')}",*writes,
        f"invoke({token},[write({src}),read({mint}),write({dst}),sign({signer})],[u8(12),u64(amount),u8(decimals)])",
        "log64(tag, amount, 0, 0, 0)","accept",""])
