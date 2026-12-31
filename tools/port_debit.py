"""Lower zero-means-all debits with a classic SPL PDA transfer.

Supported scalar postconditions are checked subtraction and an empty
remaining-balance restriction. Nontrivial restrictions fail closed.
"""
import re

from kernel_cpi import TOKEN
from port_cli import clean, numeric_constant, records, require
from port_credit import dispatch_entries
from port_records import full, identifier, marked


def unique(pattern, text, error):
    found = list(re.finditer(pattern, text, re.MULTILINE))
    require(len(found)==1,error)
    return found[0]


def declaration(module, name, kind="def"):
    # Limit matching to a single top-level declaration. Refuse overloads.
    prefix = r"@\[inline\] def" if kind=="def" else "structure"
    match = unique(r"^"+prefix+r" "+re.escape(name)+r"\b",module,"missing definition "+name)
    rest = module[match.end():]
    stop = re.search(r"(?m)^(?:@\[\w+\] |def |structure |open |namespace |end )",rest)
    return " ".join(rest[:stop.start() if stop else None].split())


def snapshot(module, name):
    # Return the four consumed members in constructor order. The trailing
    # record must be a separately typed value ignored by the computation.
    fields = full(r"where \((?P<amount>\w+) (?P<held>\w+) : UInt64\) "
                  r"\((?P<digits>\w+) (?P<bump>\w+) : UInt8\) "
                  r"\((?P<unused>\w+) : (?P<type>\w+)\)",
                  declaration(module,name,"structure"), "debit snapshot")
    require(len({fields[k] for k in ("amount","held","digits","bump","unused")})==5, "ambiguous snapshot")
    ignored = declaration(module,fields["type"],"structure")
    require(re.fullmatch(r"where(?: \([\w ]+ : (?:UInt64 := 0|Bool := false)\))+",ignored),
            "nonconstant default record")
    return fields


def subtraction(module, compute, ty, members, cs):
    use = full(r"fun (?P<v>\w+) _ => (?P<fn>\w+) (?P<policy>\w+) (?P=v)",compute,"compute call")
    shape = re.escape(ty)
    debit = full(
        r"\((?P<policy>\w+) : "+shape+r" → UInt64 → Scalar Unit\) \((?P<v>\w+) : "+shape+r"\)"
        r" : Scalar UInt64 := do Scalar\.require \((?P=v)\.(?P<a>\w+) <= (?P=v)\.(?P<b>\w+)\) (?P<err>[\w.]+)"
        r" let (?P<rest>\w+) ← Scalar\.sub (?P=v)\.(?P=b) (?P=v)\.(?P=a)"
        r" (?P=policy) (?P=v) (?P=rest) return (?P=rest)",declaration(module,use["fn"]),"checked debit")
    require([debit["a"],debit["b"]]==[members["amount"],members["held"]],"debit terms mismatch")
    full(r"\(_ : "+shape+r"\) \(_ : UInt64\) : Scalar Unit := Scalar\.pure \(\)",
         declaration(module,use["policy"]),"remaining-balance policy")
    return numeric_constant(cs,debit["err"])


def payment(module, call, group, ty, members, cs):
    fn = full(r"splAfter (?P<fn>\w+)",call,"payment effect")["fn"]
    inputs = full(
        r": SplTransferCall \(Fin (?P<group>\w+)\.count\) (?P<type>\w+) UInt64 where "
        r"tokProg := (?P<token>\w+) src := (?P<src>\w+) mint := (?P<mint>\w+) dst := (?P<dst>\w+) "
        r"auth := \.pda (?P=src) (?P<seed>[\w.]+) (?P<domain>\w+) (?P=type)\.(?P<bump>\w+) "
        r"amount := fun (?P<v>\w+) _ => (?P=v)\.(?P<value>\w+) decimals := (?P=type)\.(?P<digits>\w+) "
        r"programs := \.classic", declaration(module,fn),"signed classic transfer")
    require((inputs["group"],inputs["type"])==(group,ty),"payment signature")
    require([inputs[k] for k in ("bump","value","digits")]==[members[k] for k in ("bump","amount","digits")],
            "payment snapshot mismatch")
    raw = unique(r"^\s*def "+re.escape(inputs["seed"])+r"\s*:\s*UInt32\s*:=\s*(0x[\da-fA-F]+|\d+)\s*$",
                 cs,"expected literal PDA prefix")[1]
    seed = int(raw,0).to_bytes(4,"little")
    require(re.fullmatch(rb"[a-zA-Z0-9_]{4}",seed), "unsupported seed encoding")
    inputs["seed"] = seed.decode("ascii")
    return inputs


def query(text):
    checks = []
    first, sep, remaining = text.partition(" let ")
    require(sep and first.startswith("Query.check "), "expected debit checks")
    predicates, sep, funds = first.partition(" requireLamports ")
    require(sep and funds, "expected source and destination balances")
    for predicate in predicates.removeprefix("Query.check ").split(" Query.check "):
        if predicate.startswith("(!"):
            info = full(r"\(!\(← keyIsZero \((?P<rec>\w+)\.q\.(?P<field>\w+) (?P<role>\w+)\)\)\) (?P<err>[\w.]+)",
                        predicate,"nonzero-key guard")
        else:
            info = full(r"\(← same \((?P<rec>\w+)\.q\.(?P<field>\w+) (?P<role>\w+)\) "
                        r"\(\.account (?P<other>\w+)\)\) (?P<err>[\w.]+)",predicate,"key guard")
        checks.append(info)
    read = full(
        r"(?P<input>\w+) ← arg 1 let (?P<held>\w+) ← (?P<record>\w+)\.q\.(?P<balance>\w+) (?P<target>\w+) "
        r"let (?P<amount>\w+) := if (?P=input) == 0 then (?P=held) else (?P=input) "
        r"Query\.check \((?P=amount) > 0\) (?P<invalid>[\w.]+) "
        r"return ⟨(?P=amount), (?P=held), ← (?P<base>\w+)\.q\.(?P<digits>\w+) (?P<domain>\w+), "
        r"← (?P=base)\.q\.(?P<bump>\w+) (?P=domain), \{\}⟩",remaining,"conditional amount and return")
    require(len({read[k] for k in ("input","held","amount")})==3,"shadowed scalar binding")
    return checks, funds.split(" requireLamports "), read


def lower_debit(handler, record_source, constants, profile, dispatcher, support):
    require(support and dispatcher,"a signed debit needs the payment helpers and dispatcher")
    src, entries = dispatch_entries(handler, dispatcher, constants)
    module, schema, cs = map(clean,(support,record_source,constants))
    owner = unique(r"^namespace ([\w.]+)\s*$",module,"helper namespace")[1]
    for keyword in ("import","open"):
        unique(r"^"+keyword+" "+re.escape(owner)+r"\s*$",src,"missing payment module")
    group, names = unique(r"^accounts (\w+) := (\w+(?:, \w+)*)\s*$",module,"account list").groups()
    roles = names.split(", ")
    aliases = profile["roles"]
    require(len(roles)==len(set(roles))==len(set(aliases.values()))==7 and set(roles)==set(aliases),
            "unknown or duplicate debit role")
    for role in aliases.values():
        identifier(role)
    errors = profile["errors"]
    require(all(type(x) is int and 0<=x<2**32 for x in errors.values()), "invalid error map")
    decl = unique(r"^open "+re.escape(group)+r" in\s*$",src,"missing handler scope")
    for line in src[:decl.start()].splitlines():
        require(not line.strip() or re.fullmatch(
            r"(?:import|namespace|open)\s+[\w. ()]+|set_option autoImplicit false",line.strip()),
            "unsupported debit preamble")
    entry = full(
        r"@\[inline\] def (?P<fn>\w+) \(_ : UInt64\) : Handler 1 \(Fin (?P<group>\w+)\.count\) 9 "
        r"(?P<ty>\w+) UInt64 where targets := fun _ => (?P<target>\w+) "
        r"specs := \[\((?P<signer>\w+), \{ signer := true \}\), \((?P<domain>\w+), (?P<base>\w+)\.account \{\}\), "
        r"\((?P=target), (?P<record>\w+)\.account \{ writable := true \}\)\] errAlias := (?P<alias>[\w.]+) "
        r"read := do (?P<read>.+?) compute := (?P<compute>.+?) fields := fun _ _ _ (?P<rest>\w+) => "
        r"(?P=record)\.set \[\.(?P<balance>\w+) (?P=rest)\] "
        r"event := fun (?P<v>\w+) _ _ => ⟨(?P<opcode>[\w.]+)\.toUInt64, (?P=v)\.(?P<value>\w+), 0, 0, 0⟩ "
        r"after := (?P<effect>.+)", " ".join(src[decl.end():].split()),"debit handler")
    require(entry["group"]==group and entry["fn"] in entries,"unbound debit entry")
    tag, entry_error = entries[entry["fn"]]
    require(numeric_constant(cs,entry["opcode"])==tag and entry_error==errors["entry"] and
            numeric_constant(cs,entry["alias"])==errors["alias"],"dispatch mismatch")
    ty = entry["ty"]
    members = snapshot(module,ty)
    require(entry["value"]==members["amount"], "event payload mismatch")
    insufficient = subtraction(module,entry["compute"],ty,members,cs)
    call = payment(module,entry["effect"],group,ty,members,cs)
    checks, balances, read = query(entry["read"])
    require(all(entry[k]==read[k] for k in ("target","record","balance","domain","base")),
            "read and write refer to different records")
    domain, target, signer = (entry[k] for k in ("domain","target","signer"))
    require(call["domain"]==domain and balances==[call["dst"],call["src"]] and
            roles==[domain,target,signer,call["dst"],call["mint"],call["src"],call["token"]],
            "unexpected CPI roles")
    pairs = [(target,domain),(target,signer),(target,None),(domain,call["mint"]),(domain,call["src"])]
    require([(c["role"],c.get("other")) for c in checks]==pairs and checks[1]["field"]==checks[2]["field"],
            "incomplete key guards")
    types = records(schema)
    role_types = {domain:entry["base"],target:entry["record"]}
    names_by_role = profile["fields"]
    require(set(names_by_role)==set(role_types), "missing account field aliases")
    def field(role, name, kind):
        rec = role_types[role]
        pos = [at for key,t,at in types[rec][2] if key==name and kind==t]
        require(len(pos)==1 and name in names_by_role[role], "unknown or mistyped field "+name)
        return aliases[role]+"."+identifier(names_by_role[role][name]), pos[0]
    lines = ["program "+identifier(profile["program"]), "checked integers", "input tag:u8 asked:u64"]
    guards = [f"require tag == {tag} else {errors['instruction']}"]
    for role in (domain,target):
        marker, bad, fields, size = marked(types,role_types[role],cs)
        layout, cursor = [], 0
        visible = names_by_role[role]
        require(visible.keys() <= {f for f,_,_ in fields} and "magic" not in visible,"unrecognized field alias")
        for key,kind,pos in fields:
            if key!="magic" and key not in visible:
                continue
            if pos>cursor:
                layout.append(f"gap{cursor}:opaque{pos-cursor}")
            layout.append(identifier(visible.get(key,key))+":"+kind)
            cursor = pos+int(kind[1:])//8 if kind!="pubkey" else pos+32
        if cursor<size:
            layout.append(f"gap{cursor}:opaque{size-cursor}")
        require(len(set(x.split(":")[0] for x in layout))==len(layout), "alias collision")
        symbol = aliases[role]
        lines.append(f"account {symbol} "+("mut " if role==target else "")+"owned "+" ".join(layout))
        guards += [f"require {symbol}.lamports != 0 else {errors['rent']}",
                   f"require {symbol}.magic == {marker} else {bad}"]
    token, vault, mint, dest = [aliases[call[k]] for k in ("token","src","mint","dst")]
    lines += [f"account {aliases[signer]} signer",f"account {dest} mut",f"account {mint}",f"account {vault} mut",
              f'callee {token} "{TOKEN}"',*guards]
    for c in checks:
        role = c["role"]
        require(c["rec"]==role_types[role],"record type mismatch")
        label, offset = field(role,c["field"],"pubkey")
        comparison = (label+" == "+aliases[c["other"]]+".key" if "other" in c
                      else f"is_zero({aliases[role]}, {offset}, 32) == 0")
        lines.append(f"require {comparison} else {numeric_constant(cs,c['err'])}")
    for role in balances:
        lines.append(f"require {aliases[role]}.lamports != 0 else {errors['rent']}")
    held,_ = field(target,read["balance"],"u64")
    decimals,_ = field(domain,read["digits"],"u8")
    bump,_ = field(domain,read["bump"],"u8")
    require(decimals!=bump,"PDA and decimal bound to same field")
    seed = f'sign_with({vault}, ["{call["seed"]}", {aliases[domain]}.key, explicit_bump({bump})])'
    lines.extend(["var amount:u64 = asked", "if asked == 0", f"    amount = {held}", "end",
                  f"require amount > 0 else {numeric_constant(cs,read['invalid'])}",
                  f"require amount <= {held} else {insufficient}",f"{held} = {held} - amount",
                  f"invoke({token},[write({vault}),read({mint}),write({dest}),{seed}],[u8(12),u64(amount),u8({decimals})])",
                  "log64(tag, amount, 0, 0, 0)", "accept", ""])
    return "\n".join(lines)
