"""Parameterized authority-keyed withdrawal from a record, with inlined Scalar policy."""
import re
from kernel_cpi import TOKEN
from port_cli import clean, numeric_constant, records, require
from port_credit import dispatch_entries
from port_debit import declaration, payment, snapshot, unique
from port_inline import Flag, Inline, members
from port_records import identifier, marked, full, shape_for_close


def predicate(raw, env, address, emitter):
    """Pure disjunction of conjunctions of bound word comparisons.

    Branches select only 0/1 words. The input grammar rejects any operand
    that could fail or cause effects when evaluated unconditionally.
    """
    result="0"
    for clause in raw.split(" || "):
        term="1"
        for test in clause.split(" && "):
            comparison=full(r"(?P<name>\w+) (?P<op>==|!=) (?P<n>0|[1-9][0-9]*)",test,"word comparison")
            require(comparison["name"] in env and int(comparison["n"])<2**64,"snapshot operand")
            value=address(env[comparison["name"]],"u64")
            term=emitter.select((value,comparison["op"],comparison["n"]),term,"0")
        result=emitter.select((term,"==","1"),"1",result)
    return Flag(result)


def read_snapshot(module, fn, context, record, target, kind, group, address, emitter):
    read = full(r": Query \(Fin "+re.escape(group)+r"\.count\) 9 "+re.escape(kind)+
                r" := do (?P<bindings>.*?)return \{ (?P<fields>.+) \}",declaration(module,fn),"support record")
    env={}
    def projection(raw):
        info=full(r"← (?P<type>\w+)\.q\.(?P<field>\w+) (?P<role>\w+)",raw,"record projection")
        require((info["type"],info["role"])==(record,target),"foreign snapshot projection")
        return info["field"]
    binds=read["bindings"]
    while binds:
        match=re.match(r"let (\w+) (← \w+\.q\.\w+ \w+) ",binds)
        require(match and match[1] not in env,"unsupported projection binder")
        env[match[1]]=projection(match[2])
        binds=binds[match.end():]
    fields=members(module,kind)
    values={key:Flag("0") if ty=="Bool" else "0" for key,ty in fields.items()}
    assigned=set()
    for pair in read["fields"].split(", "):
        key,sep,raw=pair.partition(" := ")
        require(key not in assigned and fields.get(key) in ("Bool","UInt64"),"invalid record field")
        assigned.add(key)
        if fields[key]=="Bool":
            require(sep,"missing Boolean expression")
            val=predicate(raw,env,address,emitter)
        elif not sep:
            require(key in env,"unknown shorthand field")
            val=address(env[key],"u64")
        elif raw.startswith("if "):
            q=full(r"if (?P<a>\w+) == (?P<value>[\w.]+) then 0 else (?P<b>\w+)",raw,"conditional field")
            a=address(env[q["a"]],"u8")
            b=address(env[q["b"]],"u64")
            val=emitter.select((a,"==",str(numeric_constant(context,q["value"]))),"0",b)
        elif raw.startswith("(") and raw.endswith(").toUInt64"):
            val=emitter.let("u64("+address(projection(raw[1:-len(").toUInt64")]),"u16")+")")
        else:
            val=address(projection(raw),"u64")
        values[key]=val
    return values


def lower_guarded(handler, record_source, constants, profile, dispatcher, support):
    module, library, cs, schema = map(clean,(handler,support,constants,record_source))
    _, entries = dispatch_entries(handler,dispatcher,constants)
    name=identifier(profile["entry"])
    tag,count_error=entries[name]
    errors=profile["errors"]
    require(all(type(x) is int and 0<=x<2**32 for x in errors.values()) and count_error==errors["entry"],
            "unexpected errors")
    group,names=unique(r"^accounts (\w+) := (\w+(?:, \w+)*)\s*$",module,"account list").groups()
    roles=names.split(", ")
    labels=profile["roles"]
    require(len(set(roles))==len(roles)==len(set(labels.values()))==7 and set(roles)==set(labels),"role map")
    base,dest,owner,out,mint,vault,token=[identifier(labels[k]) for k in roles]
    args=full(
        r"\((?P<now>\w+) : UInt64\) : Handler 1 \(Fin (?P<group>\w+)\.count\) 9 (?P<ty>\w+) UInt64 := "
        r"(?P<fn>\w+) (?P<tag>[\w.]+) \(keyIsZero \((?P<rec>\w+)\.q\.(?P<key>\w+) (?P<target>\w+)\)\) "
        r"\(same \((?P=rec)\.q\.(?P=key) (?P=target)\) \(\.account (?P<signer>\w+)\)\) "
        r"\((?P=rec)\.q\.(?P<field>\w+) (?P=target)\) (?P<read>\w+) (?P<rule>\w+) "
        r"\(fun (?P<value>\w+) => (?P=rec)\.set \[\.(?P=field) (?P=value)\]\) (?P=now)",
        declaration(module,name),"debit specialization")
    require(args["group"]==group and numeric_constant(cs,args["tag"])==tag,"dispatch changed")
    record,ty=args["rec"],args["ty"]
    h=full(
        r"\((?P<op>\w+) : UInt8\) \((?P<zero>\w+) : Query \(Fin (?P<group>\w+)\.count\) 9 Bool\) "
        r"\((?P<match>\w+) : Query \(Fin (?P=group)\.count\) 9 Bool\) "
        r"\((?P<held>\w+) : Query \(Fin (?P=group)\.count\) 9 UInt64\) "
        r"\((?P<behind>\w+) : Query \(Fin (?P=group)\.count\) 9 (?P<kind>\w+)\) "
        r"\((?P<rule>\w+) : (?P<ty>\w+) → UInt64 → Scalar Unit\) \((?P<set>\w+) : UInt64 → Writes\) "
        r"\(_ : UInt64\) : Handler 1 \(Fin (?P=group)\.count\) 9 (?P=ty) UInt64 where "
        r"targets := fun _ => (?P<target>\w+) specs := \[\((?P<signer>\w+), \{ signer := true \}\), "
        r"\((?P<domain>\w+), (?P<base>\w+)\.account \{\}\), \((?P=target), (?P<rec>\w+)\.account \{ writable := true \}\)\] "
        r"errAlias := (?P<alias>[\w.]+) read := do "
        r"Query\.check \(← same \((?P=rec)\.q\.(?P<parent>\w+) (?P=target)\) \(\.account (?P=domain)\)\) (?P<link>[\w.]+) "
        r"Query\.check \(← (?P=match)\) (?P<unauth>[\w.]+) Query\.check \(!\(← (?P=zero)\)\) (?P<empty>[\w.]+) "
        r"Query\.check \(← same \((?P=base)\.q\.(?P<mintkey>\w+) (?P=domain)\) \(\.account (?P<mint>\w+)\)\) (?P<wrong_mint>[\w.]+) "
        r"Query\.check \(← same \((?P=base)\.q\.(?P<vaultkey>\w+) (?P=domain)\) \(\.account (?P<vault>\w+)\)\) (?P<wrong_vault>[\w.]+) "
        r"requireLamports (?P<out>\w+) requireLamports (?P=vault) let (?P<amount>\w+) ← arg 1 "
        r"Query\.check \((?P=amount) > 0\) (?P<invalid>[\w.]+) let (?P<b>\w+) ← (?P=behind) "
        r"return ⟨(?P=amount), ← (?P=held), ← (?P=base)\.q\.(?P<digits>\w+) (?P=domain), "
        r"← (?P=base)\.q\.(?P<bump>\w+) (?P=domain), (?P=b)⟩ "
        r"compute := fun (?P<v>\w+) _ => (?P<compute>\w+) (?P=rule) (?P=v) "
        r"fields := fun _ _ _ (?P<r>\w+) => (?P=set) (?P=r) "
        r"event := fun (?P<e>\w+) _ _ => ⟨(?P=op)\.toUInt64, (?P=e)\.(?P<event>\w+), 0, 0, 0⟩ "
        r"after := (?P<effect>.+)",declaration(module,args["fn"]),"guarded debit")
    require(all(h[k]==args[k] for k in ("group","ty","target","signer","rec")),"wrapper mismatch")
    require(numeric_constant(cs,h["alias"])==errors["alias"],"alias error changed")
    fields=snapshot(module,ty)
    require(fields["type"]==h["kind"] and fields["amount"]==h["event"],"wrong snapshot")
    call=payment(module,h["effect"],group,ty,fields,cs)
    require(roles==[h[k] for k in ("domain","target","signer","out","mint","vault")]+[call["token"]]
            and all(h[k]==call[other] for k,other in (("domain","domain"),("mint","mint"),("out","dst"),("vault","src"))),
            "payment role mismatch")
    debit=full(
        r"\((?P<policy>\w+) : "+re.escape(ty)+r" → UInt64 → Scalar Unit\) \((?P<v>\w+) : "+re.escape(ty)+r"\)"
        r" : Scalar UInt64 := do Scalar\.require \((?P=v)\.(?P<a>\w+) <= (?P=v)\.(?P<b>\w+)\) (?P<err>[\w.]+)"
        r" let (?P<rest>\w+) ← Scalar\.sub (?P=v)\.(?P=b) (?P=v)\.(?P=a)"
        r" (?P=policy) (?P=v) (?P=rest) return (?P=rest)",declaration(module,h["compute"]),"scalar debit")
    require([debit["a"],debit["b"]]==[fields["amount"],fields["held"]],"invalid debit")
    types=records(schema)
    lines=["program "+identifier(profile["program"]),"checked integers","input tag:u8 amount:u64"]
    guards=[f"require tag == {tag} else {errors['instruction']}"]
    shapes={}
    for role,tyname in ((roles[0],h["base"]),(roles[1],record)):
        stamp,err,layout,size=marked(types,tyname,cs)
        symbol=labels[role]
        spec=profile["layout"][role]
        for alias in (*spec["fields"].values(),*spec["gaps"].values()):
            identifier(alias)
        shape=shape_for_close(layout,size,0,spec)
        shapes[role]={k:(t,at) for k,t,at in layout}
        lines.append("account "+symbol+(" mut" if role==roles[1] else "")+" owned "+shape)
        guards.extend([f"require {symbol}.lamports != 0 else {errors['rent']}",
                       f"require {symbol}.magic == {stamp} else {err}"])
    def address(role,f,t):
        require(shapes[role][f][0]==t,"projection type mismatch")
        return labels[role]+"."+profile["layout"][role]["fields"][f]
    def local(f,t):
        return address(roles[1],f,t)
    def ext(f,t):
        return address(roles[0],f,t)
    def err(k):
        return numeric_constant(cs,h[k])
    authority=local(args["key"],"pubkey")
    held=local(args["field"],"u64")
    digits,bump=ext(h["digits"],"u8"),ext(h["bump"],"u8")
    require(digits!=bump,"invalid bump")
    lines.extend([f"account {owner} signer",f"account {out} mut",f"account {mint}",f"account {vault} mut",
                  f'callee {token} "{TOKEN}"',*guards,
                  f"require {local(h['parent'],'pubkey')} == {base}.key else {err('link')}",
                  f"require {authority} == {owner}.key else {err('unauth')}",
                  f"require is_zero({dest}, {shapes[roles[1]][args['key']][1]}, 32) == 0 else {err('empty')}",
                  f"require {ext(h['mintkey'],'pubkey')} == {mint}.key else {err('wrong_mint')}",
                  f"require {ext(h['vaultkey'],'pubkey')} == {vault}.key else {err('wrong_vault')}",
                  f"require {out}.lamports != 0 else {errors['rent']}", f"require {vault}.lamports != 0 else {errors['rent']}",
                  f"require amount > 0 else {err('invalid')}",f"require amount <= {held} else {numeric_constant(cs,debit['err'])}",
                  f"let left:u64 = {held} - amount"])
    emitter=Inline(module,library,cs,errors["overflow"])
    backing=read_snapshot(module,args["read"],cs,record,roles[1],h["kind"],group,local,emitter)
    value={fields["amount"]:"amount",fields["held"]:held,fields["digits"]:digits,fields["bump"]:bump,fields["unused"]:backing}
    require(emitter.apply("",args["rule"],[value,"left"]) is None,"missing withdrawal policy")
    seed=f'sign_with({vault}, ["{call["seed"]}", {base}.key, explicit_bump({bump})])'
    lines.extend([*emitter.lines,f"{held} = left",
                  f"invoke({token},[write({vault}),read({mint}),write({out}),{seed}],[u8(12),u64(amount),u8({digits})])",
                  "log64(tag, amount, 0, 0, 0)","accept",""])
    return "\n".join(lines)
