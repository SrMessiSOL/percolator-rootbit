"""Search an indexed record, reduce paired counters and reset the matched slot."""
import re
from port_cli import clean, dispatch_target, records, require
from port_credit import data_fields
from port_flow import stripped, distinct
from port_records import full, extent, marked, number, identifier


def members(signature):
    groups=re.findall(r"\(([\w ]+) : (UInt64|UInt8|Bool)\)",signature)
    require(" ".join(f"({names} : {ty})" for names,ty in groups)==signature,"unsupported aggregate type")
    names=[field for fields,_ in groups for field in fields.split()]
    distinct(names)
    return {field:ty for fields,ty in groups for field in fields.split()}


def parse(source):
    body=" ".join(stripped(source,"accounts").split())
    return full(
        r"accounts (?P<group>\w+) := (?P<a>\w+), (?P<b>\w+) "
        r"@\[inline\] def (?P<test>\w+) \((?P<key>\w+) (?P<j>\w+) : UInt64\) : Query \(Fin (?P=group)\.count\) 1 Bool := do "
        r"let (?P<alive>\w+) ← Rec\.(?P<I>\w+)\.qAt\.(?P<live>\w+) (?P=group)\.(?P=b) \((?P<B>\w+)\.(?P<offset>\w+) (?P=j)\) "
        r"Query\.branch \((?P=alive) != 0\) \(do return \(← Rec\.(?P=I)\.qAt\.(?P<id>\w+) (?P=group)\.(?P=b) "
        r"\((?P=B)\.(?P=offset) (?P=j)\)\) == (?P=key)\) \(Query\.pure false\) "
        r"@\[inline\] def (?P<search>\w+) \((?P<query>\w+) : UInt64\) : Query \(Fin (?P=group)\.count\) 1 UInt64 := "
        r"findMapList \((?P=test) (?P=query)\) (?P=B)\.(?P=offset) \(queryFail (?P<missing>[\w.]+)\) \[(?P<indices>[0-9, ]+)\] "
        r"structure (?P<seen>\w+) where (?P<types>.*?) structure (?P<result>\w+) where (?P<outputs>.*?) "
        r"@\[noinline\] def (?P<pick>\w+) \((?P<cond>\w+) : Bool\) \((?P<t>\w+) (?P<f>\w+) : UInt64\) : UInt64 := "
        r"if (?P=cond) then (?P=t) else (?P=f) "
        r"@\[inline\] def (?P<calc>\w+) \((?P<w>\w+) : (?P=seen)\) : Scalar (?P=result) := do (?P<ops>.*?) "
        r"return ⟨(?P<returns>[^⟩]+)⟩ "
        r"@\[inline\] def (?P<reset>\w+) \((?P<v>\w+) : (?P=seen)\) \((?P<next>\w+) : Writes\) : Writes := "
        r"condWrites \((?P=v)\.(?P<gain>\w+) == 0\) \(Rec\.(?P=I)\.initAt (?P=v)\.(?P<base>\w+) \(default : Rec\.(?P=I)\) (?P=next)\) "
        r"\(Rec\.(?P=I)\.setAt (?P=v)\.(?P=base) \[\.raw0 \((?P=v)\.(?P<word>\w+) &&& ~~~\(\(0xFF : UInt64\) <<< (?P<shift>\d+)\)\), "
        r"(?P<clear>[^\]]+)\] (?P=next)\) "
        r"open (?P=group) in @\[inline\] def (?P<entry>\w+) \(_ : UInt64\) : Handler 2 \(Fin (?P=group)\.count\) 1 (?P=seen) (?P=result) where "
        r"targets := fun (?P<i>\w+) => if (?P=i) = 0 then (?P=a) else (?P=b) "
        r"specs := \[\((?P=a), (?P<A>\w+)\.account \{ writable := true \}\), "
        r"\((?P=b), (?P=B)\.accountOf (?P=B)\.accountSize \{ writable := true \}\)\] "
        r"distinct := \[\((?P=a), (?P=b)\), \((?P=b), (?P=a)\)\] errAlias := (?P<alias>[\w.]+) "
        r"read := do check \(\(← ixLen\) == 1\) Err\.invalidInstructionData "
        r"let (?P<state>\w+) ← (?P=A)\.q\.(?P<status>\w+) (?P=a) check \((?P=state) == (?P<before>[\w.]+) \|\| (?P=state) == (?P<after>[\w.]+)\) (?P<errstate>[\w.]+) "
        r"let (?P=base) ← (?P=search) \(← (?P=A)\.q\.(?P<needle>\w+) (?P=a)\) "
        r"check \(← same \(Rec\.(?P=I)\.qAt\.(?P<keyfield>\w+) (?P=b) (?P=base)\) \(\.account (?P=a)\)\) (?P<errkey>[\w.]+) "
        r"let (?P<side>\w+) ← Rec\.(?P=I)\.qAt\.(?P<sidefield>\w+) (?P=b) (?P=base) "
        r"check \((?P=side) != (?P<flat>[\w.]+)\) (?P<errside>[\w.]+) "
        r"return \{ (?P=base), (?P=side), (?P=word) := ← Rec\.(?P=I)\.qAt\.raw0 (?P=b) (?P=base) (?P<reads>[^{}]+) \} "
        r"compute := fun (?P<p>\w+) _ => (?P=calc) (?P=p) fields := fun (?P<index>\w+) (?P<r>\w+) _ (?P<n>\w+) => "
        r"if (?P=index) = 0 then (?P=A)\.set \[(?P<wa>[^\]]+)\] else (?P=B)\.set \[(?P<wb>[^\]]+)\] "
        r"\((?P=reset) (?P=r) \.nil\) event := fun (?P<z>\w+) (?P<slot>\w+) _ => ⟨(?P<tag>\d+), (?P=slot), (?P=z)\.(?P<logged>\w+), 0, 0⟩",
        body,"search and reset")


def calculations(g):
    p,s=g["pick"],g["w"]
    return full(
        rf"let (?P<yes>\w+) := {s}\.{g['side']} == (?P<side>[\w.]+) "
        rf"Scalar\.require \({s}\.(?P<entry>\w+) == {p} (?P=yes) {s}\.(?P<x>\w+) {s}\.(?P<y>\w+)\) (?P<err>[\w.]+) "
        rf"let (?P<c>\w+) := {p} (?P=yes) {s}\.(?P<c1>\w+) {s}\.(?P<c2>\w+) "
        rf"let (?P<u>\w+) := {p} (?P=yes) {s}\.(?P<u1>\w+) {s}\.(?P<u2>\w+) "
        rf"let (?P<h>\w+) ← Scalar\.ite \((?P=u) ≤ (?P=c)\) \(Scalar\.pure {s}\.(?P<units>\w+)\) "
        rf"\(mulDivFloor {s}\.(?P=units) (?P=c) (?P=u)\) "
        rf"Scalar\.require \({s}\.(?P<allowed>\w+) \|\| (?P=h) == 0\) (?P<errnonzero>[\w.]+) "
        rf"let (?P<reduced>[\w']+) ← checkedSub (?P=c) (?P=h) let (?P<removed>[\w']+) ← checkedSub (?P=u) {s}\.(?P=units) "
        r"(?P<changes>.*)",g["ops"],"paired bounded reduction")


def lower_search(handler,record_source,constants,profile,dispatcher):
    source,wrapper,tag=dispatch_target(handler,dispatcher,constants)
    g=parse(source)
    c=calculations(g)
    schema,cs=map(clean,(record_source,constants))
    cfg=profile["layouts"]
    errors=profile["errors"]
    def code(k):return number(cs,g[k])
    require(g["entry"]==wrapper[3] and int(g["tag"])==tag and number(cs,wrapper[4])==errors["entry"]
            and code("alias")==errors["alias"],"wrong selector or alias policy")
    require((code("before"),code("after"))==(0,1),"unknown state partition")
    roles=profile["roles"]
    a,b,A,B,I=[g[k] for k in ("a","b","A","B","I")]
    distinct([a,b]);distinct([A,B,I])
    require(set(roles)=={a,b},"invalid role set")
    x,y=map(identifier,(roles[a],roles[b]));distinct([x,y])
    types=records(schema)
    magic,bad,af,aw=marked(types,A,cs)
    stamp,invalid,bf,bw=marked(types,B,cs)
    item,capacity,tail=extent(schema,types,cs,B)
    marker,_,cells,stride=types[I]
    require(item==I and marker is None and stride%8==0 and all(t in ("pubkey","u8","u16","u32","u64") for _,t,_ in cells),
            "unexpected element layout")
    require(g["indices"].split(", ")==[str(i) for i in range(capacity)],"search must cover every index in order")
    formula=rf"(?m)^@\[inline\] def {B}\.{g['offset']} \((\w+) : UInt64\) : UInt64 := {B}\.size \+ {I}\.size \* \1\s*$"
    require(len(re.findall(formula,schema))==1,"array address changed")
    def off(fields,key,kind):
        hits=[pos for k,t,pos in fields if key==k and t==kind]
        require(len(hits)==1,"invalid field type for "+key)
        return hits[0]
    def path(rec,key,kind="u64"):
        off(af if rec==A else bf,key,kind)
        require(key in cfg[rec]["fields"],"unmapped field")
        return (x if rec==A else y)+"."+identifier(cfg[rec]["fields"][key])
    def layout(rec,fields,width):
        return data_fields(cfg[rec],fields,width,set(cfg[rec]["fields"]))
    state=path(A,g["status"],"u8")
    needle=path(A,g["needle"])
    live=off(cells,g["live"],"u8")
    match=off(cells,g["id"],"u64")
    key=off(cells,g["keyfield"],"pubkey")
    side=off(cells,g["sidefield"],"u8")
    shift=int(g["shift"])
    require(shift==side*8 and side<8 and code("flat")==0,"mask must clear selected byte")
    reset=[]
    for term in g["clear"].split(", "):
        m=re.fullmatch(r"\.(\w+) 0",term)
        require(m,"expected zero word")
        at=off(cells,m[1],"u64")
        require(at>=8 and at%8==0,"unsafe array reset")
        reset.append(at)
    distinct(reset)
    snap=members(g["types"])
    outputs=members(g["outputs"])
    require(set(outputs.values())=={"UInt64"},"expected word results")
    expected={g["base"]:"UInt64",g["word"]:"UInt64",g["side"]:"UInt8"}
    bindings={};loads={};predicates=[]
    reads=g["reads"]
    while reads:
        m=re.match(r"(\w+) := (.+?)(?:,? (?=\w+ := )|$)",reads)
        require(m and m[1] not in expected,"invalid snapshot binding")
        target,expression=m.groups()
        expected[target]="UInt64"
        if expression==g["state"]+" == "+g["after"]:
            expected[target]="Bool";predicates.append(target)
        elif cell:=re.fullmatch(rf"← Rec\.{I}\.qAt\.(\w+) {b} {g['base']}",expression):
            loads[target]=off(cells,cell[1],"u64")
        else:
            r=re.fullmatch(r"← (\w+)\.q\.(\w+) (\w+)",expression)
            require(r and {A:a,B:b}.get(r[1])==r[3],"unknown record read")
            bindings[target]=path(r[1],r[2])
        reads=reads[m.end():]
    require(expected==snap and predicates==[c["allowed"]],"snapshot members differ")
    distinct(list(bindings.values()));distinct(list(loads.values()))
    local=profile["locals"]
    require(local.keys()==loads.keys(),"unmapped array snapshot")
    distinct([identifier(n) for n in local.values()])
    require(c["units"]==g["logged"] and all(k in local for k in [c["units"],c["entry"],g["gain"]]),"wrong result sources")
    units,entry,gain=local[c["units"]],local[c["entry"]],local[g["gain"]]
    require(all(c[k] in bindings for k in ("x","y","c1","c2","u1","u2")),"missing pair")
    left,right,long,short,first,second=[bindings[c[k]] for k in ("x","y","c1","c2","u1","u2")]
    distinct([left,right,long,short,first,second])
    selected=number(cs,c["side"])
    require(0<selected<=255,"invalid pair discriminant")
    overflow=errors["overflow"]
    checks=[];updates=[]
    # Link each positional result to the physical write named by the handler.
    result_map={}
    for rec,terms in ((A,g["wa"]),(B,g["wb"])):
        for term in terms.split(", "):
            w=re.fullmatch(rf"\.(\w+) {g['n']}\.(\w+)",term)
            require(w and w[2] not in result_map,"invalid duplicate write")
            result_map[w[2]]=path(rec,w[1])
    require(result_map.keys()==outputs.keys(),"missing result field")
    distinct(list(result_map.values()))
    returns=g["returns"].split(", ")
    require(len(returns)==len(outputs),"return arity")
    by_expr=dict(zip(returns,(result_map[o] for o in outputs)))
    require(len(by_expr)==len(outputs),"ambiguous return")
    for delta,l,r in (("reduced","c1","c2"),("removed","u1","u2")):
        pair=g["pick"]+" "+c["yes"]+" "
        require(by_expr.pop(pair+c[delta]+" "+g["w"]+"."+c[l],None)==bindings[c[l]] and
                by_expr.pop(pair+g["w"]+"."+c[r]+" "+c[delta],None)==bindings[c[r]],"bad selected-counter write")
    names=[g["w"],c["yes"],c["c"],c["u"],c["h"],c["reduced"],c["removed"]]
    require(c["changes"].startswith("let "),"missing updates")
    for change in c["changes"][4:].split(" let "):
        op=re.fullmatch(rf"([\w']+) ← (checkedSub|checkedAdd) {g['w']}\.(\w+) (1|{g['w']}\.\w+)",change)
        require(op and op[3] in bindings,"unsupported balance adjustment")
        names.append(op[1])
        dest=bindings[op[3]]
        require(by_expr.pop(op[1],None)==dest,"update reads a different balance")
        arg=op[4]
        if arg!="1":
            keyname=arg.split(".")[1]
            require(keyname in local,"unresolved delta")
            arg=local[keyname]
        if op[2]=="checkedAdd":
            check=f"{dest} <= 18446744073709551615 - {arg}";symbol="+"
        else:
            check=f"{dest} > 0" if arg=="1" else f"{dest} >= {arg}";symbol="-"
        checks.append(f"require {check} else {overflow}")
        updates.append(f"{dest} = {dest} {symbol} {arg}")
    distinct(names)
    require(not by_expr,"unresolved arithmetic")
    return "\n".join([
        "program "+identifier(profile["program"]),"checked integers","input tag:u8",
        f"account {x} mut owned "+layout(A,af,aw),f"account {y} mut owned prefix "+layout(B,bf,bw),
        f"require {x}.lamports != 0 else {errors['rent']}",f"require {x}.magic == {magic} else {bad}",
        f"require {y}.lamports != 0 else {errors['rent']}",f"require data_len({y}) == {bw+tail} else {errors['size']}",
        f"require {y}.magic == {stamp} else {invalid}",f"require tag == {tag} else {errors['instruction']}",
        f"require {state} <= 1 else {code('errstate')}",f"var offset:u64 = {tail}",f"for j in 0..{capacity}",
        f"    if load8({y}, {bw+live} + j * {stride}) != 0",
        f"        if load64({y}, {bw+match} + j * {stride}) == {needle}",
        f"            offset = j * {stride}","            break","        end","    end","done",
        f"require offset < {tail} else {code('missing')}",f"let base:u64 = {bw} + offset",
        f"require key_matches({y}, base + {key}, {x}) == 1 else {code('errkey')}",
        f"let side:u64 = load8({y}, base + {side})",f"require side != 0 else {code('errside')}",
        *(f"let {local[k]}:u64 = load64({y}, base + {pos})" for k,pos in sorted(loads.items(),key=lambda item:item[1])),
        f"var index:u64 = {right}",f"var contracts:u64 = {short}",f"var basis:u64 = {second}",
        f"if side == {selected}",f"    index = {left}",f"    contracts = {long}",f"    basis = {first}","end",
        f"require {entry} == index else {number(cs,c['err'])}",f"var held:u64 = {units}","if basis > contracts",
        f"    held = u64(u128({units}) * u128(contracts) / u128(basis))","end",
        f"if {state} == 0",f"    require held == 0 else {number(cs,c['errnonzero'])}","end",
        f"require contracts >= held else {overflow}",f"require basis >= {units} else {overflow}",*checks,
        f"if side == {selected}",f"    {long} = contracts - held",f"    {first} = basis - {units}","else",
        f"    {short} = contracts - held",f"    {second} = basis - {units}","end",*updates,
        f"if {gain} == 0",f"    for k in 0..{stride//8}",f"        store64(tail({y}), offset + k * 8, 0)",
        "    done","else",f"    let tagword:u64 = load64({y}, base)",f"    let flat:u64 = tagword - side * {1<<shift}",
        f"    store64(tail({y}), offset, flat)",
        *(f"    store64(tail({y}), offset + {at}, 0)" for at in sorted(reset)),
        "end",f"log64(tag, clock_slot(), {units}, 0, 0)","accept",""])
