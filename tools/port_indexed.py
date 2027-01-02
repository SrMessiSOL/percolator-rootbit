"""A checked ratio payout to an indexed record with a terminal scalar flow.

Resolve record reads, guarded array offsets, same-key checks, snapshot
members and exact write targets before creating a program. Unsupported
cross-field transfers, nonzero array resets or extra effects are rejected.
"""
import re
from port_cli import WIDTH, clean, dispatch_target, records, require
from port_credit import data_fields
from port_records import extent, full, marked, number, identifier
from port_flow import transfer_matrix, schedule, stripped, distinct


def lower_indexed(handler, record_source, constants, profile, dispatcher, support):
    schema,cs=map(clean,(record_source,constants))
    types=records(schema)
    src,wrapper,tag=dispatch_target(handler,dispatcher,constants)
    template=" ".join(stripped(src,"accounts").split())
    # Extract the role bindings first. Keep all references to the handler,
    # entry, targets and declared shape linked by their binder names.
    spec=full(
        r"accounts (?P<group>\w+) := (?P<from>\w+), (?P<to>\w+) "
        r"structure (?P<s>\w+) where \((?P<words>[\w ]+) : UInt64\) \((?P<flags>[\w ]+) : Bool\) "
        r"structure (?P<result>\w+) where \((?P<left>\w+) (?P<right>\w+) : UInt64\) (?P<out>\w+) : (?P<shape>\w+) "
        r"open (?P=group) in @\[inline\] def (?P<name>\w+) \(_ : UInt64\) : Handler 2 \(Fin (?P=group)\.count\) 2 (?P=s) (?P=result) where "
        r"targets := fun (?P<index>\w+) => if (?P=index) = 0 then (?P=from) else (?P=to) "
        r"specs := \[\((?P=from), Rec\.(?P<A>\w+)\.account \{ writable := true \}\), "
        r"\((?P=to), Rec\.(?P<B>\w+)\.accountOf Rec\.(?P=B)\.accountSize \{ writable := true \}\)\] "
        r"distinct := \[\((?P=from), (?P=to)\), \((?P=to), (?P=from)\)\] errAlias := (?P<alias>[\w.]+) "
        r"read := do (?P<reads>.+?) return ⟨(?P<values>[^⟩]+)⟩ compute := fun (?P<v>\w+) _ => do (?P<expr>.+?) "
        r"fields := fun (?P<i>\w+) (?P=v) _ (?P<n>\w+) => if (?P=i) = 0 then Rec\.(?P=A)\.set \[(?P<updates>[^\]]+)\] "
        r"else Rec\.(?P=B)\.Put\.writes \(\.(?P<credit>\w+) (?P=n)\.(?P=right)\) "
        r"\(Rec\.(?P<item>\w+)\.initAt (?P=v)\.(?P<base>\w+) ⟨(?P<zeros>[^⟩]+)⟩\) "
        r"event := fun (?P=v) (?P<slot>\w+) _ => ⟨(?P<code>\d+), (?P=slot), (?P=v)\.(?P<logged>\w+), 0, 0⟩",
        template, "indexed ratio handler")
    a,b=spec["from"],spec["to"]
    A,B,I=spec["A"],spec["B"],spec["item"]
    distinct([a,b]);distinct([A,B,I])
    roles=profile["roles"]
    require(set(roles)=={a,b} and len(set(roles.values()))==2, "ambiguous roles")
    identifier(profile["program"])
    x,y=identifier(roles[a]),identifier(roles[b])
    errors=profile["errors"]
    require(all(type(v) is int and 0<=v<2**32 for v in errors.values()),"invalid error code")
    require(wrapper[3]==spec["name"] and number(cs,wrapper[4])==errors["entry"]
            and number(cs,spec["alias"])==errors["alias"] and int(spec["code"])==tag, "dispatch mismatch")
    m,err_m,af,aw=marked(types,A,cs)
    p,err_p,bf,bw=marked(types,B,cs)
    item,capacity,tail=extent(schema,types,cs,B)
    _,_,cells,stride=types[I]
    require(item==I and stride%8==0 and capacity<=256 and types[I][0] is None, "array shape")
    formula=rf"(?m)^@\[inline\] def {B}\.placeOff \((\w+) : UInt64\) : UInt64 := {B}\.size \+ {I}\.size \* \1\s*$"
    require(len(re.findall(formula,schema))==1,"unsupported array indexing")
    require(spec["zeros"].split(", ")==["Pubkey.zero" if k=="pubkey" else "0" for _,k,_ in cells],
            "nonzero element reset")
    def lookup(fields,k,typ):
        hits=[off for name,kind,off in fields if name==k and kind==typ]
        require(len(hits)==1,"unexpected type or missing field "+k)
        return hits[0]

    def field(role,k,kind):
        record,fields=(A,af) if role==a else (B,bf)
        lookup(fields,k,kind)
        return roles[role]+"."+profile["layouts"][record]["fields"][k]

    def layout(name,fields,size):
        config=profile["layouts"][name]
        return data_fields(config,fields,size,set(config["fields"]))

    guards=full(
        rf"check \(\(← ixLen\) == 2\) Err\.invalidInstructionData let (?P<idx>\w+) ← argByteAt 1 "
        rf"check \((?P=idx)\.toUInt64 < (?P<count>\w+)\) Err\.invalidArgument "
        rf"let (?P<base>\w+) := Rec\.{B}\.placeOff (?P=idx)\.toUInt64 "
        rf"check \(\(← Rec\.{A}\.q\.(?P<status>\w+) {a}\) == (?P<state>\w+)\) (?P<statuserr>[\w.]+) "
        rf"check \(← same \(Rec\.{B}\.q\.(?P<bk>\w+) {b}\) \(Rec\.{A}\.q\.(?P<ak>\w+) {a}\)\) (?P<linkerr>[\w.]+) "
        rf"check \(\(← Rec\.{I}\.qAt\.(?P<live>\w+) {b} (?P=base)\) != 0\) (?P<emptyerr>[\w.]+) "
        rf"check \(← same \(Rec\.{I}\.qAt\.(?P<key>\w+) {b} (?P=base)\) \(\.account {a}\)\) (?P<keyerr>[\w.]+) "
        r"check \((?P<conditions>.+)\) (?P<cond_err>[\w.]+)",spec["reads"],"array checks")
    require(number(cs,guards["count"])==capacity, "array length mismatch")
    def code(key):return number(cs,guards[key])
    def access(name,typ):
        off=lookup(cells,name,typ)
        suffix=f" + {off}" if off else ""
        return f"load{WIDTH[typ]*8}({y}, base{suffix})"
    out=[f"program {profile['program']}","checked integers","input tag:u8 slot:u8",
         f"account {x} mut owned "+layout(A,af,aw),f"account {y} mut owned prefix "+layout(B,bf,bw),
         f"require {x}.lamports != 0 else {errors['rent']}",f"require {x}.magic == {m} else {err_m}",
         f"require {y}.lamports != 0 else {errors['rent']}",f"require data_len({y}) == {bw+tail} else {errors['size']}",
         f"require {y}.magic == {p} else {err_p}",f"require tag == {tag} else {errors['instruction']}",
         f"require slot < {capacity} else {errors['index']}",
         f"require {field(a,guards['status'],'u8')} == {code('state')} else {code('statuserr')}",
         f"require {field(b,guards['bk'],'pubkey')} == {field(a,guards['ak'],'pubkey')} else {code('linkerr')}",
         f"let offset:u64 = u64(slot) * {stride}",f"let base:u64 = {bw} + offset",
         f"require {access(guards['live'],'u8')} != 0 else {code('emptyerr')}",
         f"require key_matches({y}, base + {lookup(cells,guards['key'],'pubkey')}, {x}) == 1 else {code('keyerr')}"]
    base=guards["base"]
    for condition in guards["conditions"].split(" && "):
        c=full(rf"\(← Rec\.{I}\.qAt\.(?P<f>\w+) {b} {base}\) == (?P<val>[\w.]+)",condition,"indexed equality")
        typ,=[k for key,k,_ in cells if key==c["f"]]
        require(typ in ("u8","u64"),"unsupported condition width")
        out.append(f"require {access(c['f'],typ)} == {number(cs,c['val'])} else {code('cond_err')}")
    return finish(spec,cs,roles,profile,guards,support,af,access,field,lookup,stride,out)


def finish(spec,cs,roles,profile,guards,support,af,access,field,lookup,stride,out):
    a,b,A,B,I=[spec[k] for k in ("from","to","A","B","item")]
    x,y=roles[a],roles[b]
    vars_=spec["words"].split()
    flags=spec["flags"].split()
    source=spec["values"].split(", ")
    distinct(vars_+flags)
    require(len(source)==len(vars_)+len(flags) and source[0]==guards["base"] and vars_[0]==spec["base"],
            "unknown scalar snapshot")
    raw={}
    vals={}
    for name,term in zip(vars_[1:]+flags,source[1:],strict=True):
        if name in flags:
            q=full(rf"← keyIsZero \(Rec\.{A}\.q\.(?P<f>\w+) {a}\)",term,"key test")
            vals[name]=lookup(af,q["f"],"pubkey")
        elif m:=re.fullmatch(rf"← Rec\.{I}\.qAt\.(\w+) {b} {guards['base']}",term):
            vals[name]=access(m[1],"u64")
        else:
            q=full(r"← Rec\.(?P<record>\w+)\.q\.(?P<f>\w+) (?P<role>\w+)",term,"record read")
            role=q["role"]
            require({a:A,b:B}.get(role)==q["record"],"wrong record")
            raw[name]=q["f"]
            vals[name]=field(role,q["f"],"u64")
    v,n=spec["v"],spec["n"]
    calc=full(
        rf"let (?P<pay>\w+) ← Scalar\.mulDiv {v}\.(?P<gain>\w+) "
        rf"\(if {v}\.(?P<den>\w+) == 0 then 0 else {v}\.(?P<num>\w+)\) "
        rf"\(if {v}\.(?P=den) == 0 then 1 else {v}\.(?P=den)\) "
        rf"Scalar\.require \((?P=pay) <= {v}\.(?P<pool>\w+)\) (?P<err>[\w.]+) "
        rf"let (?P<remainder>\w+) ← Scalar\.sub {v}\.(?P<total>\w+) {v}\.(?P=gain) "
        rf"let (?P<balance>\w+) ← Scalar\.add {v}\.(?P<capital>\w+) (?P=pay) "
        rf"let (?P<flow>\w+) ← (?P<helper>\w+) (?P=remainder) \({v}\.(?P=pool) - (?P=pay)\) (?P<args>.+) "
        r"return ⟨(?P=remainder), (?P=balance), (?P=flow)⟩",spec["expr"],"checked ratio transfer")
    distinct([v,calc["pay"],calc["remainder"],calc["balance"],calc["flow"]])
    helper,shape,outputs,table=transfer_matrix(support)
    require(helper==calc["helper"] and shape==spec["shape"],"unresolved helper")
    args=calc["args"].split()
    count=len(next(iter(table)))
    require(len(args)==len(outputs)-1+count and count>0,"helper signature")
    inputs=[calc["pool"]]
    conditions=[]
    for arg in args[:-count]:
        ref=full(rf"{v}\.(?P<key>\w+)",arg,"flow operand")["key"]
        inputs.append(ref)
    for arg in args[-count:]:
        flag=full(rf"(?:\(!{v}\.(?P<neg>\w+)\)|{v}\.(?P<pos>\w+))",arg,"flow condition")
        ref=flag["neg"] or flag["pos"]
        require(ref in flags,"unbound key")
        conditions.append((vals[ref],bool(flag["neg"])))
    require(all(k in raw and vals[k].startswith(x+".") for k in [calc["total"],*inputs]),"wrong debit source")
    distinct([raw[k] for k in [calc["total"],*inputs]])
    updates=["."+raw[k]+" "+n+"."+spec["out"]+"."+o for k,o in zip(inputs,outputs,strict=True)]
    updates.append("."+raw[calc["total"]]+" "+n+"."+spec["left"])
    require(sorted(spec["updates"].split(", "))==sorted(updates),"mismatched write targets")
    require(vals[calc["capital"]]==field(b,spec["credit"],"u64"),"unexpected credit target")
    require(spec["logged"]==calc["gain"] and vals[spec["logged"]].startswith("load64("),"wrong event value")
    require(calc["num"] in raw and calc["den"] in raw,"ratio must use record words")
    rate,den,pool,total,capital=[vals[calc[k]] for k in ("num","den","pool","total","capital")]
    overflow=profile["errors"]["overflow"]
    out += [f"let gain:u64 = {vals[calc['gain']]}", "var pay:u64 = 0", f"if {den} > 0",
            f"    let share:u128 = u128(gain) * u128({rate}) / u128({den})",
            f"    require share <= 18446744073709551615 else {overflow}", "    pay = u64(share)", "end",
            f"require pay <= {pool} else {number(cs,calc['err'])}",
            f"require gain <= {total} else {overflow}",
            f"require pay <= 18446744073709551615 - {capital} else {overflow}",
            f"let gains:u64 = {total} - gain",f"{total} = gains",f"{pool} = {pool} - pay",
            f"{capital} = {capital} + pay", "if gains == 0"]
    out += schedule(table,conditions,[vals[k].split(".")[1] for k in inputs],x,overflow)
    out += ["end", f"for j in 0..{stride//8}", f"    store64(tail({y}), offset + j * 8, 0)", "done",
            "log64(tag, clock_slot(), gain, 0, 0)", "accept",""]
    return "\n".join(out)
