"""Strict lowering of create/close forms on fixed marked records.

An ABI profile supplies names, mapped error numbers and expected permissions.
All account sizes, key origins, predicates, offsets and loop bounds come from
the input Handler, dispatcher, records and constants. Reject other syntax.
"""
import re
from port_cli import ID, WIDTH, clean, dispatch_target, numeric_constant, records, require


def full(pattern, source, context):
    match = re.fullmatch(pattern, source)
    require(match is not None, "unsupported "+context)
    return match.groupdict()


def identifier(name):
    require(isinstance(name, str) and re.fullmatch(ID, name), "invalid identifier")
    return name


def number(source, text):
    return int(text) if text.isdecimal() else numeric_constant(source, text)


def extent(schema, types, constants, record):
    matches = re.findall(
        r"(?m)^@\[reducible\]\s+def "+re.escape(record)+r"\.accountSize\s*:\s*UInt64\s*:=\s*"
        + re.escape(record)+r"\.size\s*\+\s*(\w+)\.size\s*\*\s*(\w+)\s*$", schema)
    require(len(matches)==1, "unsupported array extent")
    item, count = matches[0]
    n = numeric_constant(constants, count)
    require(item in types and 0<n<=1024, "invalid array bound")
    return item, n, types[item][3] * n


def marked(types, record, constants):
    require(record in types, "missing target record")
    marker, error, fields, size = types[record]
    require(marker is not None, "expected a marked record")
    return int.from_bytes(marker.encode("ascii"),"little"), numeric_constant(constants,error), fields, size


def record_target(handler,dispatcher,constants,profile):
    """Resolve one named close export when several share a row predicate."""
    if "entry" not in profile:
        src,wrapper,tag=dispatch_target(handler,dispatcher,constants)
        return src,wrapper[3],number(clean(constants),wrapper[4]),tag
    from port_credit import dispatch_entries
    src,entries=dispatch_entries(handler,dispatcher,constants)
    name=identifier(profile["entry"])
    require(name in entries,"unknown record entry")
    groups=list(re.finditer(r"(?m)^accounts (\w+) := \w+(?:, \w+)*[ \t]*$",src))
    blocks=list(re.finditer(r"(?m)^open (\w+) in[ \t]*$",src))
    require(len(groups)==len(blocks)==len(entries)>0,"inconsistent record groups")
    require(len({m[1] for m in groups})==len(groups)
            and {m[1] for m in groups}=={m[1] for m in blocks},"ambiguous record group")
    require(all(not src[m.end():n.start()].strip() for m,n in zip(groups,groups[1:]))
            and groups[-1].end()<blocks[0].start(),"interleaved role declarations")
    declarations={m[1]:m[0] for m in groups}
    shared=src[groups[-1].end():blocks[0].start()]
    bodies={}
    for i,m in enumerate(blocks):
        body=src[m.start():blocks[i+1].start() if i+1<len(blocks) else len(src)]
        exports=[fn for fn in entries if re.search(r"(?m)^@\[inline\] def "+re.escape(fn)+r" ",body)]
        require(len(exports)==1 and exports[0] not in bodies,"ambiguous record export")
        bodies[exports[0]]=declarations[m[1]]+shared+body
    tag,code=entries[name]
    return src[:groups[0].start()]+bodies[name],name,code,tag


def lower_record(handler, record_source, constants, profile, dispatcher, linked_selector):
    src, entry, entry_error, tag = record_target(handler,dispatcher,constants,profile)
    start = re.search(r"(?m)^accounts\b", src)
    require(start is not None, "missing accounts form")
    for line in src[:start.start()].splitlines():
        require(not line.strip() or re.fullmatch(
            r"(?:import|namespace|open)\s+[\w. ()]+|set_option autoImplicit false", line.strip()),
            "unsupported preamble")
    src = " ".join(src[start.start():].split())
    schema, constants = map(clean, (record_source, constants))
    types = records(schema)
    declaration = re.match(r"accounts (\w+) := (\w+(?:, \w+)*) ", src)
    require(declaration is not None, "unsupported accounts")
    group, names = declaration.groups()
    roles = names.split(", ")
    abi = profile["roles"]
    require(set(roles)==set(abi) and len(set(abi.values()))==len(roles), "invalid account aliases")
    for name in [*abi.values(),*profile["fields"].values(), *profile["gaps"].values()]:
        identifier(name)
    require(set(profile["fields"]).isdisjoint(profile["gaps"]), "ambiguous field alias")
    for key, code in profile["errors"].items():
        require(type(code) is int and 0 <= code < 2**32, "invalid error code")
    require(entry_error == profile["errors"]["entry"], "entry error changed")
    header = ["program "+identifier(profile["program"]), "checked integers", "input tag:u8"]
    rest = src[declaration.end():]
    if rest.startswith("structure "):
        require(linked_selector is None, "initialization needs an explicit tag guard")
        body = initialize(rest, group, roles, entry, tag, schema, types, constants, profile)
    else:
        require(linked_selector is None or linked_selector==tag, "wrong linked selector")
        body = retire(rest, group, roles, entry, tag, schema, types, constants, profile, linked_selector)
    return "\n".join([*header, *body, "accept", ""])


def initialize(src, group, roles, name, tag, schema, types, cs, profile):
    # A transparent default-initializer followed by clearing the entire
    # fixed array. The field map may change names, never source expressions.
    g = full(
        r"structure (?P<seen>\w+) where \((?P<members>\w+(?: \w+)*) : Pubkey\) "
        r"@\[inline\] def (?P<spec>\w+) : AccountSpec \(Fin (?P<group>\w+)\.count\) where "
        r"writable := true signer := true owner := \.program minSize := (?P<rec>\w+)\.accountSize "
        r"exactSize := some (?P=rec)\.accountSize tag := some \(0, 0\) errTag := Err\.accountAlreadyInitialized "
        r"@\[inline\] def (?P<init>\w+) \((?P<v>\w+) : (?P=seen)\) : Writes := "
        r"Writes\.putZeroWords (?P=rec)\.size \(\((?P=rec)\.accountSize - (?P=rec)\.size\) / 8\) <\| "
        r"(?P=rec)\.init \{ \(default : (?P=rec)\) with (?P<updates>[^}]+) \} "
        r"open (?P=group) in @\[inline\] def (?P<name>\w+) \(_ : UInt64\) : "
        r"Handler 1 \(Fin (?P=group)\.count\) 1 (?P=seen) Unit where targets := fun _ => (?P<target>\w+) "
        r"specs := \[\((?P<source>\w+), (?P<base>\w+)\.account \{\}\), \((?P=target), (?P=spec)\), "
        r"\((?P<author>\w+), \{ signer := true \}\)\] errAlias := (?P<alias>[\w.]+) "
        r"read := do check \(\(← ixLen\) == 1\) Err\.invalidInstructionData "
        r"return ⟨(?P<keys>[^⟩]+)⟩ compute := fun _ _ => (?:Pure\.)?pure \(\) "
        r"fields := fun _ (?P<s>\w+) _ _ => (?P=init) (?P=s) "
        r"event := fun _ (?P<t>\w+) _ => ⟨(?P<tag>\d+), (?P=t), 0, 0, 0⟩",
        src, "fresh-record initializer")
    require((g["group"],g["name"],int(g["tag"])) == (group,name,tag), "initializer entry mismatch")
    require(roles == [g["source"],g["target"],g["author"]], "account order changed")
    error = profile["errors"]
    require(numeric_constant(cs,g["alias"])==error["alias"], "alias error changed")
    source, dest, author = (profile["roles"][k] for k in roles)
    magic, bad, _, base = marked(types, g["base"],cs)
    record = g["rec"]
    stamp, _, fields, header = marked(types,record,cs)
    _, _, tail = extent(schema,types,cs,record)
    require(header%8==0 and tail%8==0, "incomplete array clearing")
    members = g["members"].split()
    keys = g["keys"].split(", ")
    require(len(members)==len(keys)==len(set(members)), "invalid snapshot")
    bound = {}
    for member, operand in zip(members,keys,strict=True):
        role = full(r"← readKey (?P<role>\w+)",operand,"key read")["role"]
        require(role in roles, "unknown key role")
        bound[member] = profile["roles"][role]+".key"
    updates = {}
    indices = {field:i for i,(field,kind,_) in enumerate(fields) if kind=="pubkey"}
    for assignment in g["updates"].split(", "):
        u = full(r"(?P<field>\w+) := "+re.escape(g["v"])+r"\.(?P<member>\w+)",assignment,"record update")
        f = u["field"]
        require(f in indices and u["member"] in bound and f not in updates, "invalid key assignment")
        updates[f] = bound[u["member"]]
    require(updates and set(profile["fields"])==set(updates), "incorrect key aliases")
    prefix = fields[:max(indices[f] for f in updates)+1]
    names = [profile["fields"].get(f,f) for f,_,_ in prefix]
    require(len(names)==len(set(names)), "duplicate field alias")
    writes = []
    for (field,kind,_), symbol in zip(prefix,names,strict=True):
        require(kind!="pubkey" or field in updates, "unbound key in written prefix")
        value = str(stamp) if field=="magic" else updates.get(field,"0")
        writes.append(f"{dest}.{symbol} = {value}")
    require(set(profile["gaps"])=={"body"}, "unsupported reference layout")
    padded = profile["gaps"]["body"]
    require(padded!="magic", "duplicate body alias")
    shape = " ".join(f"{label}:{f[1]}" for label,f in zip(names,prefix,strict=True))
    return [f"account {source} owned magic:u32 {padded}:opaque{base-4}",
            f"account {dest} signer mut owned prefix {shape}", f"account {author} signer",
            f"require tag == {tag} else {error['instruction']}",
            f"require {source}.lamports != 0 else {error['rent']}",
            f"require {source}.magic == {magic} else {bad}",
            f"require {dest}.lamports != 0 else {error['rent']}",
            f"require data_len({dest}) == {header+tail} else {error['size']}",
            f"require {dest}.magic == 0 else {error['used']}",
            *writes,f"zero_tail({dest})","let now:u64 = clock_slot()",f"log64({tag}, now, 0, 0, 0)"]


def shape_for_close(fields, size, tail, profile, split=None):
    # Each opaque region is identified by its first unobserved record
    # member. Never take a byte offset or length from an ABI profile.
    aliases, gaps = profile["fields"], profile["gaps"]
    layout = []
    in_gap = False
    present = {"magic", *(f for f,_,_ in fields)}
    if tail:
        present.add("array")
    require("magic" not in aliases and "magic" not in gaps and
            aliases.keys() <= present and gaps.keys() <= present, "unknown layout member")
    for field, kind, offset in fields:
        if field == split:
            # Keep the full little-endian predicate. The low byte is also
            # the authority operand consumed by the public close primitive.
            require(kind=="u32" and field in aliases, "expected u32 bounty flag")
            layout.append((aliases[field],"u8",offset))
            layout.extend((f"flag{i}","u8",offset+i) for i in range(1,4))
            in_gap = False
        elif field in aliases or field=="magic":
            layout.append((aliases.get(field,field),kind,offset))
            in_gap = False
        elif field in gaps:
            layout.append((gaps[field],None,offset))
            in_gap = True
        else:
            require(in_gap, "unnamed record gap")
    if tail:
        require("array" in gaps, "missing array name")
        layout.append((gaps["array"],None,size))
    require(len(set(n for n,_,_ in layout))==len(layout), "duplicate close field name")
    result = []
    for (name,kind,start),(_,_,end) in zip(layout, layout[1:]+[(None,None,size+tail)], strict=True):
        if kind is not None:
            require(end-start==WIDTH[kind], "layout discontinuity")
        result.append(f"{name}:{kind or 'opaque'+str(end-start)}")
    return " ".join(result)


def array_check(helper, function, schema, types, record, item, count, source, error, empty_byte=None):
    # Only compact a conjunction when every index of the array is read
    # exactly once in order, with the same byte projection and zero test.
    g = full(
        r"@\[inline\] def (?P<name>\w+) \{ι : Type\} \{l : Nat\} \((?P<arg>\w+) : ι\) : "
        r"Query ι l Bool := do (?P<reads>.+) return (?P<test>.+)",helper,"array predicate")
    require(g["name"]==function, "unknown predicate")
    variables = []
    projection = None
    for index, assignment in enumerate(g["reads"].removeprefix("let ").split(" let ")):
        v = full(
            r"(?P<var>\w+) ← (?P<ns>\w+)\.(?P<item>\w+)\.qAt\.(?P<field>\w+) (?P<arg>\w+) "
            r"\((?P=ns)\.(?P<record>\w+)\.(?P<offset>\w+) (?P<index>\d+)\)",
            assignment, "array access")
        require((v["arg"],v["item"],v["record"],int(v["index"]))==(g["arg"],item,record,index),
                "array access changed")
        key = v["ns"],v["field"],v["offset"]
        require(projection in (None,key) and v["var"] not in variables, "mixed array projection")
        projection = key
        variables.append(v["var"])
    require(len(variables)==count and g["test"]==" && ".join(v+" == 0" for v in variables),
            "partial or nonzero array test")
    namespace,field,offset = projection
    require(re.search(r"(?m)^namespace (?:\w+\.)*"+re.escape(namespace)+r"\s*$",schema),
            "array namespace mismatch")
    expected = (r"(?m)^@\[inline\] def "+re.escape(record+"."+offset)+r" \((\w+) : UInt64\) : UInt64 := "
                +re.escape(record)+r"\.size \+ "+re.escape(item)+r"\.size \* \1\s*$")
    require(len(re.findall(expected,schema))==1, "unknown array address")
    matches = [at for f,t,at in types[item][2] if f==field and t=="u8"]
    require(len(matches)==1, "byte field required")
    if empty_byte is not None:
        require(field==empty_byte and matches==[0], "unexpected occupancy byte")
    at, stride = types[record][3]+matches[0],types[item][3]
    return [f"for i in 0..{count}", f"    require load8({source}, {at} + i * {stride}) == 0 else {error}", "done"]


def retire(src, group, roles, name, tag, schema, types, cs, profile, linked):
    helper, sep, body = src.partition("open "+group+" in ")
    require(sep, "missing close handler")
    g = full(
        r"@\[inline\] def (?P<base>\w+) \(_ : UInt64\) : Handler 1 \(Fin (?P<group>\w+)\.count\) 1 Unit Unit where "
        r"targets := fun _ => (?P<target>\w+) specs := \[\((?P=target), (?P<rec>\w+)\.account"
        r"(?P<array>Of (?P=rec)\.accountSize)? \{ writable := true \}\), "
        r"\((?P<payee>\w+), \{ (?P<signer>signer := true, )?writable := true \}\)\] "
        r"(?P<distinct>distinct := \[\((?P=target), (?P=payee)\), \((?P=payee), (?P=target)\)\] )?"
        r"errAlias := (?P<alias>[\w.]+) read := do check \(\(← ixLen\) == 1\) Err\.invalidInstructionData "
        r"(?P<checks>.+) compute := fun _ _ => Pure\.pure \(\) fields := fun _ _ _ _ => Writes\.nil "
        r"event := fun _ (?P<t>\w+) _ => ⟨(?P<tag>\d+), (?P=t), 0, 0, 0⟩ "
        r"@\[inline\] def (?P<name>\w+) \((?P<now>\w+) : UInt64\) : Handler 1 \(Fin (?P=group)\.count\) 1 Unit Unit := "
        r"\((?P=base) (?P=now)\)\.closes 0 (?P=group)\.(?P=payee)", body, "close handler")
    require((g["group"],g["name"],int(g["tag"])) == (group,name,tag), "close entry mismatch")
    require([g["target"],g["payee"]]==roles, "invalid close roles")
    source, dest = (profile["roles"][k] for k in roles)
    error = profile["errors"]
    require(numeric_constant(cs,g["alias"])==error["alias"], "alias error changed")
    signed = bool(g["signer"])
    require(profile["signer"] is signed, "refund permissions changed")
    record = g["rec"]
    magic, bad, fields, size = marked(types, record, cs)
    item,count,tail = extent(schema,types,cs,record) if g["array"] else (None,0,0)
    # No inference from an omitted recipient check. A public bounty must
    # have its own named export, unsigned payee, symmetric distinct clause,
    # checked eligibility flag, zero balances and complete empty-table test.
    bounty = profile.get("public_bounty")
    require(("public_bounty" in profile)==bool(g["distinct"]), "unexpected close authority policy")
    flag = empty_byte = None
    expected = []
    if g["distinct"]:
        require(isinstance(bounty,dict) and set(bounty)=={"flag","empty_byte","balances"}
                and profile.get("entry")==name and not signed and tail and helper,
                "invalid public bounty profile")
        flag = identifier(bounty["flag"])
        empty_byte = identifier(bounty["empty_byte"])
        balances = bounty["balances"]
        require(len(fields)>1 and fields[1]==(flag,"u32",4) and flag in profile["fields"]
                and balances and balances==[f for f,k,_ in fields if k=="u64"]
                and all(k in ("u64","pubkey") for _,k,_ in fields[2:])
                and set(balances)<=profile["fields"].keys() and "state" in error,
                "unreviewed public bounty layout")
        expected = [(flag,1), *((f,0) for f in balances)]
    shape = shape_for_close(fields,size,tail,profile,flag)
    members = {field:kind for field,kind,_ in fields}
    key = None
    lines = [f"account {source} mut owned {shape}",
             "account "+dest+(" signer" if signed else "")+" mut"]
    if linked is None:
        lines.append(f"require tag == {tag} else {error['instruction']}")
    lines.extend([f"require {source}.lamports != 0 else {error['rent']}",
                  f"require {source}.magic == {magic} else {bad}"])
    require(g["checks"].startswith("check ("), "missing checks")
    for check in g["checks"][6:].split(" check "):
        condition = full(r"\((?P<test>.+)\) (?P<error>[\w.]+)",check,"close condition")
        fail = numeric_constant(cs,condition["error"])
        if flag:
            require(helper and fail==error["state"], "changed bounty check order or rejection")
        for term in condition["test"].split(" && "):
            if term.startswith("← same "):
                require(not flag, "bounty cannot replace a stored refund key")
                match = full(r"← same \((?P<rec>\w+)\.q\.(?P<field>\w+) (?P<target>\w+)\) "
                             r"\(\.account (?P<payee>\w+)\)",term,"refund key comparison")
                require(key is None and match["payee"]==g["payee"] and
                        members.get(match["field"])=="pubkey", "invalid refund key")
                key = source+"."+profile["fields"][match["field"]]
                lines.append(f"require {key} == {dest}.key else {fail}")
            elif term.startswith("← "):
                call = full(r"← (?P<fn>\w+) (?P<arg>\w+)",term,"array call")
                require(tail and helper and call["arg"]==roles[0], "unexpected array predicate")
                require(not expected, "missing bounty checks before array")
                lines.extend(array_check(helper.strip(),call["fn"],schema,types,record,item,count,source,fail,empty_byte))
                helper = ""
                continue
            else:
                match = full(r"\(← (?P<rec>\w+)\.q\.(?P<field>\w+) (?P<target>\w+)\) == (?P<val>[\w.]+)",
                             term,"scalar close predicate")
                field = match["field"]
                kind = members.get(field)
                value = number(cs,match["val"])
                require(kind in WIDTH and kind!="pubkey" and 0<=value<1<<(8*WIDTH[kind]), "bad comparison")
                if flag:
                    require(expected and expected.pop(0)==(field,value), "invalid bounty predicate")
                lines.append(f"require {source}.{profile['fields'][field]} == {value} else {fail}")
                if field==flag:
                    lines.extend(f"require {source}.flag{i} == 0 else {fail}" for i in range(1,4))
            require(match["rec"]==record and match["target"]==roles[0], "wrong close account")
    require(not helper and not expected, "unused array helper or pending bounty check")
    if flag:
        authority = f"public_bounty({source}.{profile['fields'][flag]})"
    else:
        require(key, "missing refund check")
        authority = key if signed else f"public_refund({key})"
    return [*lines, f"require {dest}.lamports <= {2**64-1} - {source}.lamports else {error['overflow']}",
            "let now:u64 = clock_slot()",f"close({source}, {dest}, {authority})","log64(tag, now, 0, 0, 0)"]
