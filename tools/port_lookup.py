"""Lower a signed debit guarded by a shared, fixed array of optional record lookups.

Only the specification argument of Query.shared is translated. The Lean
build checks the supplied implementation theorem separately. No cached
Rootbit block, memory layout, selector number or helper formula is imported.
"""
import json
import re
from kernel_cpi import TOKEN
from port_cli import clean, numeric_constant, records, require
from port_credit import field_update, header_reset
from port_debit import unique, payment
from port_records import extent, full, identifier, marked, number, shape_for_close
from port_query_scalar import Queries, definition
from port_project import rows


def lookup_entry(source,program,constants,module_name):
    namespace=unique(r"^namespace ([\w.]+)\s*$",source,"namespace")[1]
    parent=unique(r"^namespace ([\w.]+)\s*$",program,"dispatcher namespace")[1]
    require(namespace.startswith(parent+"."),"outside dispatch namespace")
    unique(r"^import "+re.escape(module_name)+r"\s*$",program,"dispatcher import")
    unique(r"^end "+re.escape(namespace)+r"\s*\Z",source,"namespace closing")
    prefix=namespace[len(parent)+1:]
    m=unique(r"^def "+re.escape(prefix)+r"\.(\w+) \(input : Ptr\) : SolanaM Unit :=\s+"
             r"dsl_entry (\w+) LeanSVM\.getClockSlot ([\w.]+) input\s*(?=^def )",program,"trailing dispatcher")
    unique(r"^def program \(input : Ptr\) : SolanaM Unit :=\s*"
           r"unroll_entry \(dispatchRows rows Err\.invalidInstructionData input\)\s*(?=^def |^end )",
           program,"unsupported dispatcher")
    target=namespace+"."+m[1]
    opened={parent,*(p for group in re.findall(r"^open ([\w. ]+)$",program,re.M) for p in group.split())}
    tags=[tag for tag,row in rows(program,constants).items()
          if row["entry"]==target or any(x+"."+row["entry"]==target for x in opened)]
    require(len(tags)==1,"missing or ambiguous row")
    return m[2],tags[0],number(constants,m[3])


def projection(types,reference,kind,expected):
    rec,field=full_ref(reference)
    require(rec==expected and rec in types,"wrong projection record")
    offsets=[off for f,t,off in types[rec][2] if f==field and t==kind]
    require(len(offsets)==1,"wrong projection width or offset")
    return offsets[0]


def full_ref(reference):
    g=full(r"Rec\.(?P<record>\w+)\.(?P<field>\w+)Off",reference,"offset reference")
    return g["record"],g["field"]


def emit_query(q,source,fn,item,matched,types,account):
    signature=full(r"\((?P<origin>\w+) : ι\) \((?P<now>\w+) (?P<offset>\w+) : UInt64\) : "
                   r"Query \(Option ι\) l Unit := do (?P<body>.+)",definition(source,fn),"lookup query")
    env={signature["now"]:"now"}
    def fetch(rec,field,kind):
        addr=projection(types,field,kind,rec)
        size={"u8":8,"u64":64}[kind]
        role,pos=(account,f"base + {addr}") if rec==item else ("found",str(addr))
        return f"load{size}({role}, {pos})"
    clauses=re.split(r" (?=let |Query\.check )",signature["body"])
    checks=0
    for clause in clauses:
        if clause.startswith("Query.check "):
            rule=full(r"Query\.check \((?P<test>.+)\) (?P<error>[\w.]+)",clause,"comparison")
            result=q.expression(rule["test"],env)
            q.emit(f"require {result} != 0 else {numeric_constant(q.cs,rule['error'])}")
            checks+=1
            continue
        bind=full(r"let (?P<name>\w+) (?P<op>←|:=) (?P<raw>.+)",clause,"query expression")
        name,raw=bind["name"],bind["raw"]
        require(name not in env,"shadowed binder")
        if bind["op"]==":=":
            value=q.expression(raw,env)
        elif raw.startswith("(") and raw.endswith(").query"):
            value=q.expression(raw[1:-len(").query")],env)
        else:
            data=full(r"Query\.(?P<size>word|byte) (?P<role>none|\(some \w+\)) (?P<at>.+)",raw,"load")
            kind={"word":"u64","byte":"u8"}[data["size"]]
            if data["role"]!="none":
                info=full(r"\((?P<offset>\w+) \+ (?P<field>[\w.]+)\)",data["at"],"row load")
                require(data["role"]=="(some "+signature["origin"]+")" and info["offset"]==signature["offset"],
                        "incorrect table index")
                value=q.bind(fetch(item,info["field"],kind))
            elif data["at"].startswith("("):
                info=full(r"\(if (?P<test>\w+) then (?P<a>[\w.]+) else (?P<b>[\w.]+)\)",data["at"],"paired field")
                require(info["test"] in env,"missing Boolean")
                value=q.choose(env[info["test"]]+" != 0",lambda:fetch(matched,info["a"],kind),
                                lambda:fetch(matched,info["b"],kind))
            else:
                value=q.bind(fetch(matched,data["at"],kind))
        env[name]=value
    require(checks>0 and clauses[-1].startswith("Query.check "),"no postcondition")


def emit_scan(source,fn,modules,types,cs,account,outer,item,count,errors,table):
    link=full(r"\{ι : Type\} \{l : Nat\} \((?P<root>\w+) : ι\) \((?P<now>\w+) : UInt64\) : "
              r"Query ι l Unit := Query\.shared (?P=root) \((?P<spec>\w+) (?P=now)\) "
              r"\((?P<impl>\w+) (?P=now)\) \((?P<proof>\w+) (?P=now)\)",definition(source,fn),"shared query")
    def module_with(pattern):
        found=[(path,src) for path,src in modules.items() if re.search(pattern,src,re.M)]
        require(len(found)==1,"ambiguous or missing support source")
        return found[0]
    path,shared=module_with(r"^@\[noinline\] def "+re.escape(link["impl"])+r"\b")
    unique(r"^import "+re.escape(path)+r"\s*$",source,"missing shared import")
    theorem=unique(r"^theorem "+re.escape(link["proof"])+r" \(([\w ]+) : UInt64\) :\s*"
                   r"(\w+) ([\w ]+) = \((\w+) (\w+)\)\.run ⟨fun _ => (\w+), ⟨0, 0⟩, (\w+), "
                   r"⟨(\w+), (\w+)⟩⟩ := by",shared,"unsupported shared theorem")
    require(theorem[2]==link["impl"] and theorem[4]==link["spec"] and
            theorem[1].split()==theorem[3].split()==list(theorem.groups()[4:]),"shared signature mismatch")
    path,library=module_with(r"^def "+re.escape(link["spec"])+r"\b")
    unique(r"^import "+re.escape(path)+r"\s*$",shared,"missing shared specification import")
    spec=full(r"\((?P<now>\w+) : UInt64\) : Query Unit 0 Unit := do (?P<calls>.+)",
              definition(library,link["spec"]),"fixed scan")
    call=re.compile(r"(\w+) \(\) (\w+) \(Rec\.(\w+)\.placeOff (\d+)\)")
    chain=list(call.finditer(spec["calls"]))
    require(" ".join(m[0] for m in chain)==spec["calls"] and [int(m[4]) for m in chain]==list(range(count))
            and all((m[1],m[2],m[3])==(chain[0][1],spec["now"],outer) for m in chain),"incomplete or reordered scan")
    row=full(
        r"\((?P<origin>\w+) : ι\) \((?P<now>\w+) (?P<offset>\w+) : UInt64\) : Query ι l Unit := do "
        r"let (?P<a>\w+) ← Query\.byte (?P=origin) \((?P=offset) \+ (?P<x>[\w.]+)\) "
        r"let (?P<b>\w+) ← Query\.byte (?P=origin) \((?P=offset) \+ (?P<y>[\w.]+)\) "
        r"Query\.branch \((?P=a) != (?P<va>[\w.]+) && (?P=b) != (?P<vb>[\w.]+)\) "
        r"\(findTrailing \(\.field (?P=origin) \((?P=offset) \+ (?P<key>[\w.]+)\)\) (?P<missing>[\w.]+) "
        r"(?P<alias>[\w.]+) \(Rec\.(?P<found>\w+)\.account \{\}\) "
        r"\((?P<fn>\w+) (?P=origin) (?P=now) (?P=offset)\)\) \(Query\.pure \(\)\)",
        definition(library,chain[0][1]),"optional lookup")
    require(number(cs,row["alias"])==errors["alias"],"lookup alias policy")
    stamp,bad,_,size=marked(types,row["found"],cs)
    q=Queries(modules,cs,errors["overflow"])
    q.emit("let now:u64 = clock_slot()")
    q.begin(f"for i in 0..{count}")
    q.emit(f"let base:u64 = {types[outer][3]} + i * {types[item][3]}")
    for key,test in [("x","va"),("y","vb")]:
        off=projection(types,row[key],"u8",item)
        q.begin(f"if load8({account}, base + {off}) != {number(cs,row[test])}")
    off=projection(types,row["key"],"pubkey",item)
    q.begin(f"lookup found = {table}[load_key({account}, base + {off})] size {size} else {number(cs,row['missing'])}")
    q.emit(f"require found.lamports != 0 else {errors['rent']}")
    q.emit(f"require load32(found, 0) == {stamp} else {bad}")
    emit_query(q,library,row["fn"],item,row["found"],types,account)
    for closer in ["endlookup","end","end","done"]:
        q.end(closer)
    require(q.depth==0,"unclosed control flow")
    return q.lines


def lower_lookup(handler,record_source,constants,profile,dispatcher,support):
    source,schema,cs,program=map(clean,(handler,record_source,constants,dispatcher))
    modules={name:clean(raw) for name,raw in json.loads(support).items()}
    types=records(schema)
    errors=profile["errors"]
    require(all(type(i) is int and 0<=i<2**32 for i in errors.values()),"invalid error code")
    entry,tag,code=lookup_entry(source,program,cs,profile["module"])
    require(code==errors["entry"],"entry error changed")
    group,accounts=unique(r"^accounts (\w+) := (\w+(?:, \w+)*)\s*$",source,"accounts").groups()
    roles=accounts.split(", ")
    aliases=profile["roles"]
    require(set(aliases)==set(roles) and len(set(aliases.values()))==len(roles)==7,"ambiguous account roles")
    domain,target,signer,out,mint,vault,token=[identifier(aliases[r]) for r in roles]
    table=identifier(profile["table"])
    # The ALL form changes the read and the two writable specs together.
    # Keep the literal-amount form exact for earlier revisions.
    sentinel=None
    writable=""
    snapshot=r"return ⟨(?P=amount), "
    if re.search(r"\bALL\b",source):
        literal=full(r": UInt64 := (?P<value>0x[0-9A-F]{16})",definition(source,"ALL"),"ALL word")
        sentinel=int(literal["value"],16)
        require(sentinel==2**64-1,"unexpected ALL word")
        writable=(r", \((?P<write_out>\w+), \{ writable := true \}\), "
                  r"\((?P<write_vault>\w+), \{ writable := true \}\)")
        snapshot=(r"let (?P<capital>\w+) ← (?P=B)\.q\.(?P<balance>\w+) (?P=target) "
                  r"return ⟨if (?P=amount) == ALL then (?P=capital) else (?P=amount), (?P=capital), ")
    spec=full(
        r"\((?P<now>\w+) : UInt64\) : Handler 1 \(Fin (?P<group>\w+)\.count\) 9 (?P<ty>\w+) UInt64 where "
        r"targets := fun _ => (?P<target>\w+) specs := \[\((?P<domain>\w+), (?P<A>\w+)\.account \{\}\), "
        r"\((?P=target), (?P<B>\w+)\.accountOf Rec\.(?P=B)\.accountSize \{ writable := true \}\), "
        r"\((?P<signer>\w+), \{ signer := true \}\)"+writable+
        r"\] distinct := \[\] errAlias := (?P<alias>[\w.]+) "
        r"read := do (?P<checks>.+?) requireLamports (?P<out>\w+) requireLamports (?P<vault>\w+) "
        r"let (?P<amount>\w+) ← arg 1 Query\.check \((?P=amount) > 0\) (?P<zero>[\w.]+) "
        r"(?P<scan>\w+) (?P=target) (?P=now) "+snapshot+r"(?P<data>[^⟩]+)⟩ "
        r"compute := fun (?P<v>\w+) _ => (?P<fn>\w+) (?P=v) "
        r"fields := fun _ _ _ (?P<new>\w+) => (?P<updates>.+?) "
        r"event := fun (?P<v2>\w+) _ _ => ⟨(?P<tag>[\w.]+)\.toUInt64, (?P=v2)\.(?P<item>\w+), 0, 0, 0⟩ "
        r"after := (?P<effect>.+)",definition(source,entry),"lookup debit")
    require(spec["group"]==group and number(cs,spec["tag"])==tag and number(cs,spec["alias"])==errors["alias"],
            "tag, group or alias mismatch")
    if sentinel is not None:
        require((spec["write_out"],spec["write_vault"])==(spec["out"],spec["vault"]),
                "incorrect writable payment accounts")
        require(len({spec["amount"],spec["capital"],spec["now"],"ALL"})==4,
                "shadowed withdrawal input")
        require("resolved" not in aliases.values() and table!="resolved","ambiguous amount local")
    snap=unique(r"^structure "+re.escape(spec["ty"])+r" where\s*"
                r"\((\w+) (\w+) (\w+) (\w+) : UInt64\)\s*\((\w+) (\w+) : UInt8\)\s*(?=^open )",
                source,"snapshot")
    fields=dict(zip(("amount","held","locked","floor","digits","bump"),snap.groups(),strict=True))
    require(len(set(fields.values()))==6 and spec["item"]==fields["amount"],"snapshot ambiguity")
    call=payment(source,spec["effect"],group,spec["ty"],fields,cs)
    require(roles==[spec[k] for k in ("domain","target","signer","out")]+[call["mint"],spec["vault"],call["token"]]
            and [call[k] for k in ("domain","dst","src")]==[spec[k] for k in ("domain","out","vault")],
            "transfer role mismatch")
    arithmetic=full(
        r"\((?P<v>\w+) : (?P<ty>\w+)\) : Scalar UInt64 := do "
        r"Scalar\.require \((?P=v)\.(?P<amount>\w+) <= (?P=v)\.(?P<held>\w+)\) (?P<funds>[\w.]+) "
        r"let (?P<new>\w+) ← Scalar\.sub (?P=v)\.(?P=held) (?P=v)\.(?P=amount) "
        r"let (?P<sum>\w+) ← Scalar\.add (?P=new) (?P=v)\.(?P<locked>\w+) "
        r"Scalar\.require \((?P=sum) >= (?P=v)\.(?P<floor>\w+)\) (?P<low>[\w.]+) return (?P=new)",
        definition(source,spec["fn"]),"checked balance rule")
    require(arithmetic["ty"]==spec["ty"] and all(arithmetic[k]==fields[k] for k in ("amount","held","locked","floor")),
            "inconsistent balance projection")
    a,b=spec["A"],spec["B"]
    item,count,tail=extent(schema,types,cs,b)
    unique(r"^@\[inline\] def "+b+r"\.placeOff \((\w+) : UInt64\) : UInt64 := "+b+r"\.size \+ "
           +item+r"\.size \* \1\s*$",schema,"unsupported index formula")
    lines=["program "+identifier(profile["program"]),"checked integers","input tag:u8 amount:u64"]
    guards=[f"require tag == {tag} else {errors['instruction']}"]
    def address(role,record,field,t):
        require((role,record) in ((roles[0],a),(roles[1],b)) and
                any((f,k)==(field,t) for f,k,_ in types[record][2]),"unresolved projection")
        return aliases[role]+"."+profile["layout"][role]["fields"][field]
    for role,rec in zip(roles[:2],[a,b],strict=True):
        stamp,err,layout,size=marked(types,rec,cs)
        abi=profile["layout"][role]
        for alias in (*abi["fields"].values(),*abi["gaps"].values()):
            identifier(alias)
        desc=shape_for_close(layout,size,tail if rec==b else 0,abi)
        label=aliases[role]
        lines.append("account "+label+(" mut" if rec==b else "")+" owned "+desc)
        guards.extend([f"require {label}.lamports != 0 else {errors['rent']}",f"require {label}.magic == {stamp} else {err}"])
    pairs=[]
    for check in spec["checks"].split("Query.check ")[1:]:
        test=full(r"\(← same \((?P<record>\w+)\.q\.(?P<field>\w+) (?P<role>\w+)\) \(\.account (?P<key>\w+)\)\) "
                  r"(?P<error>[\w.]+)",check.strip(),"key equality")
        key=address(test["role"],test["record"],test["field"],"pubkey")
        pairs.append((test["role"],test["key"]))
        guards.append(f"require {key} == {aliases[test['key']]}.key else {number(cs,test['error'])}")
    require(spec["checks"].startswith("Query.check ") and pairs==[(roles[1],roles[0]),(roles[1],roles[2]),
            (roles[0],roles[4]),(roles[0],roles[5])],"missing or reordered key checks")
    values=[]
    if sentinel is not None:
        values.append(address(spec["target"],b,spec["balance"],"u64"))
    for raw,t in zip(spec["data"].split(", "),["u64"]*(3-len(values))+["u8"]*2,strict=True):
        info=full(r"← (?P<record>\w+)\.q\.(?P<field>\w+) (?P<role>\w+)",raw,"snapshot projection")
        values.append(address(info["role"],info["record"],info["field"],t))
    held,locked,floor,digits,bump=values
    write,word=field_update(spec["updates"],b,spec["new"])
    require(held==address(roles[1],b,write,"u64") and len(set(values))==5,"incorrect debit target")
    reset=header_reset(schema,types,b,word)
    require(sentinel is None or reset is not None,"ALL withdrawal requires the header reset")
    extra=[]
    if reset:
        require(reset in profile["layout"][roles[1]]["fields"],"missing header field")
        extra.append(address(roles[1],b,reset,"u32")+" = 0")
    lines.extend([f"account {signer} signer",f"account {out} mut",f"account {mint}",f"account {vault} mut",
                  f'callee {token} "{TOKEN}"',f"account {table} remaining lookup {255-len(roles)}",*guards,
                  f"require {out}.lamports != 0 else {errors['rent']}",f"require {vault}.lamports != 0 else {errors['rent']}",
                  f"require amount > 0 else {number(cs,spec['zero'])}"])
    lines.extend(emit_scan(source,spec["scan"],modules,types,cs,target,b,item,count,errors,table))
    # Only the input word must be positive. Snapshot the resolved amount
    # before the write so the transfer and event see it even for an empty account.
    amount="amount"
    if sentinel is not None:
        amount="resolved"
        lines.extend(["var resolved:u64 = amount",f"if amount == {sentinel}",f"    resolved = {held}","end"])
    seed=f'sign_with({vault}, ["{call["seed"]}", {domain}.key, explicit_bump({bump})])'
    lines.extend([f"require {amount} <= {held} else {number(cs,arithmetic['funds'])}",f"let left:u64 = {held} - {amount}",
                  f"require {locked} <= 18446744073709551615 - left else {errors['overflow']}",
                  f"require left + {locked} >= {floor} else {number(cs,arithmetic['low'])}",
                  f"{held} = left",*extra,f"invoke({token},[write({vault}),read({mint}),write({out}),{seed}],[u8(12),u64({amount}),u8({digits})])",
                  f"log64(tag, {amount}, 0, 0, 0)","accept",""])
    return "\n".join(lines)
