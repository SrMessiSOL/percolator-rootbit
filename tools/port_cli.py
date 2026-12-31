"""Strict first lowering of the LeanSVM Handler DSL to canonical Rootbit source.

Fixed marked records, key copies and scalar snapshots with checked clock guards are supported.
A completed lowering is not a certification: the shared compiler, ABI profile
and differential execution are checked separately. No fallback or code stubs.
"""
import argparse
import json
import re
from pathlib import Path

ID = r"[A-Za-z_][A-Za-z_0-9]*"
WIDTH = {"u8": 1, "u16": 2, "u32": 4, "u64": 8, "pubkey": 32}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def clean(source):
    # Lean block comments may nest. Keep every non-comment token.
    out, depth, i = [], 0, 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            out.append(" ")
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
        else:
            out.append(source[i])
            i += 1
    require(depth == 0, "unterminated comment")
    return "".join(out)


def records(source):
    result = {}
    starts = list(re.finditer(r"(?m)^svm_struct\s+(\w+)\s+(marker\s+\"([A-Z]{4})\"\s+error\s+([\w.]+)|unmarked)\s+where\s*\n", source))
    require(len(starts) == len(re.findall(r"(?m)^svm_struct\b", source)), "unsupported record declaration")
    for row in starts:
        name, _, marker, error = row.groups()
        tail = source[row.end():].splitlines()
        fields = [("magic", "u32", 0)] if marker else []
        end = 4 if marker else 0
        for line in tail:
            if not line.lstrip().startswith("|"):
                break
            m = re.fullmatch(r"\s*\|\s*(\w+)\s*:\s*(\w+)\s*@\s*(\d+)\s*", line)
            require(m is not None, "unsupported record field")
            key, kind, offset = m.groups()
            offset = int(offset)
            require(kind in WIDTH and offset == end and key not in [f[0] for f in fields], "non-packed or unsupported field")
            fields.append((key, kind, offset))
            end += WIDTH[kind]
        require(end > (4 if marker else 0) and name not in result, "empty or duplicate record")
        result[name] = (marker, error, fields, end)
    require(result, "no records found")
    return result


FORM = re.compile(r"""
accounts (?P<group>\w+) := (?P<roles>\w+(?:,\s*\w+)*)
\s+open (?P=group) in
\s+@\[inline\] def (?P<handler>\w+) \(_ : UInt64\) : Handler 1 \(Fin (?P=group)\.count\) 1 Pubkey Unit where
\s+targets := fun _ => (?P<target>\w+)
\s+specs := \[\((?P=target), (?P<record>\w+)\.accountOf (?P=record)\.accountSize \{ writable := true \}\), \((?P<authority>\w+), \{ signer := true \}\)\]
\s+errAlias := (?P<alias>[\w.]+)
\s+read := do
\s+check \(\(← ixLen\) == 1\) Err\.invalidInstructionData
\s+check \(← same \((?P=record)\.q\.(?P<ownerfield>\w+) (?P=target)\) \(\.account (?P=authority)\)\) (?P<ownererr>[\w.]+)
\s+readKey (?P<source>\w+)
\s+compute := fun _ _ => Pure\.pure \(\)
\s+fields := fun _ (?P<value>\w+) _ _ => (?P=record)\.set \[\.(?P<destfield>\w+) (?P=value)\]
\s+event := fun _ slot _ => ⟨(?P<tag>\d+), slot, 0, 0, 0⟩
\s+def \w+ \(input : Ptr\) : SolanaM Unit := dsl_entry exactly (?P=handler) LeanSVM\.getClockSlot 1 input
""".replace("\n", "").replace("    ", ""))


def numeric_constant(source, name):
    # Only literal definitions in this supported source subset.
    key = name.split(".")[-1]
    matches = re.findall(r"(?m)^\s*def " + re.escape(key) + r"\s*:\s*UInt(?:8|16|32|64)\s*:=\s*([0-9_]+)\s*$", source)
    require(len(matches) == 1, "missing/ambiguous numeric constant: " + name)
    return int(matches[0].replace("_", ""))


def dispatch_target(handler, dispatcher, constants):
    """Bind a standalone Handler to its separate, named exact entry.

    Read the wrapper in its defining namespace and resolve the row through
    the dispatcher's open namespaces. Never infer the opcode from a filename
    or trust that the first event word alone selects an entry.
    """
    src, program, cs = map(clean, (handler, dispatcher, constants))
    def one(pattern, source, reason):
        found = list(re.finditer(pattern, source, re.MULTILINE))
        require(len(found) == 1, reason)
        return found[0]

    namespace = one(r"^namespace ([\w.]+)\s*$", src, "ambiguous handler namespace")[1]
    parent = one(r"^namespace ([\w.]+)\s*$", program, "ambiguous dispatcher namespace")[1]
    require(namespace.startswith(parent+"."), "handler outside dispatcher namespace")
    require(re.search(r"^import "+re.escape(namespace)+r"\s*$", program, re.M), "handler import missing")
    prefix = re.escape(namespace[len(parent)+1:])
    wrapper = one(
        r"^def "+prefix+r"\.(\w+)\s+(\(input : Ptr\) : SolanaM Unit :=\s+"
        r"dsl_entry exactly (\w+) LeanSVM\.getClockSlot ([\w.]+) input)\s*(?=^def )",
        program, "missing or unsupported exact entry")
    entry = namespace+"."+wrapper[1]
    opened = [parent]+[part for line in re.findall(r"^open ([\w. ]+)$", program, re.M)
                       for part in line.split()]
    table = one(r"^def rows : OpcodeRows :=\s*\[([^\]]+)\]\s*(?=^def )", program, "missing dispatcher rows")
    pairs = table[1].strip()
    require(pairs.startswith("(") and pairs.endswith(")"), "invalid dispatcher table")
    one(r"^def program \(input : Ptr\) : SolanaM Unit :=\s*"
        r"unroll_entry \(dispatchRows rows Err\.invalidInstructionData input\)\s*(?=^def |^end )",
        program, "unsupported dispatcher")
    rows = []
    for pair in re.split(r"\)\s*,\s*\(", pairs[1:-1]):
        match = re.fullmatch(r"\s*([\w.]+)\s*,\s*([\w.]+)\s*", pair)
        require(match is not None, "unsupported dispatcher row")
        opcode = int(match[1]) if match[1].isdecimal() else numeric_constant(cs, match[1])
        require(0 <= opcode < 256 and all(k != opcode for k, _ in rows), "invalid or duplicate opcode")
        rows.append((opcode, match[2]))
    tags = [k for k, ref in rows if entry == ref or any(entry == p+"."+ref for p in opened)]
    event = one(r"^\s*event\s*:= fun [\w ]+ => ⟨([\w.]+),", src, "expected an event tag")
    if event[1].isdecimal():
        event_tag = int(event[1])
    else:
        require(event[1].endswith(".toUInt64"), "event tag must be a literal or a widened selector")
        event_tag = numeric_constant(cs, event[1].removesuffix(".toUInt64"))
    require(tags == [event_tag], "dispatcher entry and event disagree")
    end = one(r"^end "+re.escape(namespace)+r"\s*\Z", src, "expected handler namespace end")
    return src[:end.start()], wrapper, tags[0]


def attach_dispatcher(handler, dispatcher, constants):
    src, wrapper, _ = dispatch_target(handler, dispatcher, constants)
    # The exact checked-entry grammar in lower_key and lower_scalar also
    # requires a matching handler name and supported account-count error.
    return src+"def "+wrapper[1]+" "+wrapper[2]+"\n"


def lower_key(handler, record_source, constants, profile):
    src, rs, cs = map(clean, (handler, record_source, constants))
    start = re.search(r"(?m)^accounts\b", src)
    require(start is not None, "no accounts form")
    # Do not ignore extra operations after the entry or helper definitions
    # before the accounts form. Imports, namespace, open and one set_option
    # are the only permitted preamble lines.
    for line in src[:start.start()].splitlines():
        line = line.strip()
        require(not line or re.fullmatch(r"(?:import|namespace|open)\s+[\w. ()]+|set_option autoImplicit false", line), "unsupported preamble")
    body = src[start.start():].strip()
    body = re.sub(r"\s+end [\w.]+\s*$", "", body).strip()
    body = re.sub(r"\s+", " ", body)
    m = FORM.fullmatch(body)
    require(m is not None, "unsupported Handler form")
    g = m.groupdict()
    role_order = [r.strip() for r in g["roles"].split(",")]
    require(role_order == [g[x] for x in ("target", "authority", "source")] and len(set(role_order)) == 3,
            "unsupported account order or alias")
    rec = records(rs)
    name = g["record"]
    marker, magicerr, fields, base = rec[name]
    require(marker is not None, "target must have marker")
    sizes = re.findall(r"(?m)^\s*@\[reducible\]\s+def " + re.escape(name) +
                       r"\.accountSize\s*:\s*UInt64\s*:=\s*" + re.escape(name) +
                       r"\.size\s*\+\s*(\w+)\.size\s*\*\s*(\w+)\s*$", rs)
    require(len(sizes) == 1, "unsupported account extent")
    item, count = sizes[0]
    extent = base + rec[item][3] * numeric_constant(cs, count)
    by_field = {f[0]: f for f in fields}
    used = [by_field[g[k]] for k in ("ownerfield", "destfield")]
    require(all(f[1] == "pubkey" for f in used), "key fields required")
    last = max(f[2] + WIDTH[f[1]] for f in used)
    roles = profile["roles"]
    aliases = profile["fields"]
    require(set(roles) == set(role_order) and len(set(roles.values())) == 3, "ABI role map")
    require(all(re.fullmatch(ID, v) for v in [profile["program"], profile["tail"], *roles.values(), *aliases.values()]), "invalid Rootbit identifier")
    require(g["alias"] == profile["alias_symbol"] and numeric_constant(cs, g["alias"]) == profile["alias_code"], "alias policy changed")
    prefix = [(aliases.get(f, f), t) for f, t, at in fields if at < last]
    prefix.append((profile["tail"], "opaque" + str(extent - last)))
    require(extent > last and len({f for f, _ in prefix}) == len(prefix), "invalid record extent or names")
    target, authority, source = (roles[g[k]] for k in ("target", "authority", "source"))
    owner, dest = (aliases.get(g[k], g[k]) for k in ("ownerfield", "destfield"))
    tag, magic = int(g["tag"]), int.from_bytes(marker.encode("ascii"), "little")
    require(0 <= tag <= 255, "invalid selector")
    bad_magic, bad_owner = numeric_constant(cs, magicerr), numeric_constant(cs, g["ownererr"])
    result = [
        "program " + profile["program"], "checked integers", "input tag:u8",
        f"account {target} mut owned " + " ".join(f"{f}:{t}" for f, t in prefix),
        f"account {authority} signer", f"account {source}",
        f"require tag == {tag} else {profile['instruction_error']}",
        f"require {target}.lamports != 0 else {profile['rent_error']}",
        f"require {target}.magic == {magic} else {bad_magic}",
        f"require {target}.{owner} == {authority}.key else {bad_owner}",
        f"{target}.{dest} = {source}.key", "let now:u64 = clock_slot()",
        f"log64({tag}, now, 0, 0, 0)", "accept"]
    return "\n".join(result) + "\n"



# A scalar snapshot has a fixed schema, resolved from its Lean structure.
# All names/offsets are discovered in the declared record. The profile only
# selects the existing Rootbit ABI names and names of unused byte ranges.
def lower_scalar(handler, record_source, constants, profile):
    import ast

    src, rs, cs = map(clean, (handler, record_source, constants))
    start = re.search(r"(?m)^accounts\b", src)
    require(start is not None, "no accounts form")
    for line in src[:start.start()].splitlines():
        line = line.strip()
        require(not line or re.fullmatch(r"(?:import|namespace|open)\s+[\w. ()]+|set_option autoImplicit false", line), "unsupported preamble")
    body = re.sub(r"\s+end [\w.]+\s*$", "", src[start.start():].strip())
    body = re.sub(r"\s+", " ", body).strip()
    shape = re.fullmatch(
        r"accounts (?P<group>\w+) := (?P<target>\w+) "
        r"structure (?P<snapshot>\w+) where (?P<schema>.*?) "
        r"open (?P=group) in @\[inline\] def (?P<handler>\w+) \(_ : UInt64\) : "
        r"Handler 1 \(Fin (?P=group)\.count\) 1 (?P=snapshot) Unit where "
        r"targets := fun _ => (?P=target) "
        r"specs := \[\((?P=target), (?P<record>\w+)\.account \{ writable := true \}\)\] "
        r"errAlias := (?P<alias>[\w.]+) read := do (?P<read>.*?) "
        r"compute := fun (?P<value>\w+) (?P<clock>\w+) => Scalar\.require \((?P<guard>.*?)\) (?P<error>[\w.]+) "
        r"fields := fun _ (?P=value) (?P<write_clock>\w+) _ => (?P=record)\.set \[(?P<writes>.*?)\] "
        r"event := fun (?P=value) (?P<clock_event>\w+) _ => ⟨(?P<event>.*?)⟩ "
        r"def \w+ \(input : Ptr\) : SolanaM Unit := dsl_entry exactly (?P=handler) LeanSVM\.getClockSlot 1 input", body)
    require(shape is not None, "unsupported scalar snapshot handler")
    g = shape.groupdict()
    marker, magicerr, fields, size = records(rs)[g["record"]]
    require(marker is not None, "marked record required")
    field = {n: (t, at) for n, t, at in fields}
    require(profile["roles"].keys() == {g["target"]}, "ABI role map")
    role = profile["roles"][g["target"]]
    require(g["alias"] == profile["alias_symbol"] and numeric_constant(cs, g["alias"]) == profile["alias_code"], "alias policy changed")
    aliases = profile["fields"]
    require(set(aliases) <= set(field) and "magic" not in aliases, "unknown field alias")
    require(all(re.fullmatch(ID, v) for v in [profile["program"], role, *aliases.values(), *profile["gaps"]]), "invalid identifier")
    require(len(set(aliases.values())) == len(aliases), "duplicate field alias")
    used = set()
    def ref(name):
        require(name in aliases, "missing alias for referenced scalar field: " + name)
        used.add(name)
        return role + "." + aliases[name]
    def constant(raw, kind=None):
        v = int(raw) if raw.isdecimal() else numeric_constant(cs, raw)
        require(0 <= v < 2**(8 * WIDTH[kind or "u64"]), "constant outside type")
        return str(v)
    declarations = []
    schema_text = g["schema"]
    for m in re.finditer(r"\(([\w ]+) : UInt(8|16|32|64)\)", schema_text):
        declarations.extend((name, "u"+m[2]) for name in m[1].split())
    require(re.sub(r"\([\w ]+ : UInt(?:8|16|32|64)\)", "", schema_text).strip() == ""
            and declarations and len({n for n, _ in declarations}) == len(declarations), "unsupported snapshot schema")
    record, target = re.escape(g["record"]), re.escape(g["target"])
    read = g["read"]
    expected_prefix = "check ((← ixLen) == 1) Err.invalidInstructionData "
    require(read.startswith(expected_prefix), "expected exact instruction length")
    read = read[len(expected_prefix):]
    guard_lines = []
    check_pattern = re.compile(r"check \(\(← "+record+r"\.q\.(\w+) "+target+r"\) (==|!=|<=|>=|<|>) ([\w.]+)\) ([\w.]+) ")
    while (m := check_pattern.match(read)):
        name, op, val, err = m.groups()
        kind, _ = field[name]
        require(kind != "pubkey", "expected scalar read")
        guard_lines.append(f"require {ref(name)} {op} {constant(val, kind)} else {numeric_constant(cs, err)}")
        read = read[m.end():]
    words = {}
    word_pattern = re.compile(r"let (\w+) ← word "+target+r" (\d+) ")
    while (m := word_pattern.match(read)):
        require(m[1] not in words, "duplicate word binding")
        at = int(m[2])
        require(at % 8 == 0 and at + 8 <= size, "invalid word read")
        words[m[1]] = at
        read = read[m.end():]
    tup = re.fullmatch(r"return ⟨(.*)⟩", read)
    require(tup is not None, "expected fixed snapshot")
    values = [x.strip() for x in tup[1].split(",")]
    require(len(values) == len(declarations), "snapshot arity")
    snapshot = {}
    for (name, typ), expr in zip(declarations, values, strict=True):
        m = re.fullmatch(r"← "+record+r"\.q\.(\w+) "+target, expr)
        if m:
            original = m[1]
            require(field[original][0] == typ, "snapshot type mismatch")
        else:
            m = re.fullmatch(r"\((\w+) >>> (\d+)\)\.toUInt(8|16|32)", expr)
            require(m is not None and m[1] in words and "u"+m[3] == typ and int(m[2]) % 8 == 0
                    and int(m[2])+8*WIDTH[typ] <= 64, "unsupported packed scalar projection")
            at = words[m[1]] + int(m[2])//8
            keys = [n for n, (kind, pos) in field.items() if kind == typ and pos == at]
            require(len(keys) == 1, "projection is not a declared record field")
            original = keys[0]
        snapshot[name] = (original, typ)
    # Translate expressions with a small typed AST. Only ordered unsigned
    # conjunctions and checked subtraction are implemented; no opaque code.
    def term(node, clock):
        if isinstance(node, ast.Constant):
            require(type(node.value) is int, "expected numeric literal")
            return constant(str(node.value)), "u64"
        if isinstance(node, ast.Name):
            require(node.id == clock, "unknown scalar name")
            return "now", "u64"
        if isinstance(node, ast.Attribute):
            require(isinstance(node.value, ast.Name) and node.value.id == g["value"]
                    and node.attr in snapshot, "unknown snapshot member")
            name, typ = snapshot[node.attr]
            return ref(name), typ
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Sub):
            lhs, lt = term(node.left, clock)
            rhs, rt = term(node.right, clock)
            require(lt == rt == "u64" and not isinstance(node.left, ast.BinOp)
                    and not isinstance(node.right, ast.BinOp), "unsupported subtraction")
            return lhs+" - "+rhs, "u64"
        raise ValueError("unsupported scalar term")
    def predicate(node):
        require(isinstance(node, ast.Compare) and len(node.ops) == 1, "expected scalar comparison")
        a, at = term(node.left, g["clock"])
        b, bt = term(node.comparators[0], g["clock"])
        op = {ast.Lt:"<", ast.LtE:"<=", ast.Gt:">", ast.GtE:">=", ast.Eq:"==", ast.NotEq:"!="}.get(type(node.ops[0]))
        require(op and at == bt, "incompatible scalar guard")
        return f"{a} {op} {b}"
    guard = ast.parse(g["guard"].replace("&&", " and "), mode="eval").body
    clauses = guard.values if isinstance(guard, ast.BoolOp) and isinstance(guard.op, ast.And) else [guard]
    compute_lines = [f"require {predicate(clause)} else {numeric_constant(cs, g['error'])}" for clause in clauses]
    writes = []
    for entry in g["writes"].split(","):
        # Header writes are emitted as one scalar field assignment only when
        # the two remaining header members are proven identical projections
        # of their initial record values, not simply discarded.
        w = re.fullmatch(r"\.header ([\w.]+) (\w+)\.(\w+) (\w+)\.(\w+)", entry.strip())
        if w:
            members = [(n, t, at) for n, t, at in fields if 4 <= at < 8]
            require([(t, at) for _, t, at in members] == [("u8",4),("u8",5),("u16",6)], "unsupported packed header")
            changed, reserved, high = (row[0] for row in members)
            require(w[2] == w[4] == g["value"] and snapshot[w[3]][0] == reserved and snapshot[w[5]][0] == high,
                    "header preservation not established")
            writes.append((changed, constant(w[1], "u8")))
            continue
        w = re.fullmatch(r"\.(\w+) ([\w.]+)", entry.strip())
        require(w is not None and w[1] in field and field[w[1]][0] != "pubkey", "unsupported scalar write")
        if w[2] == g["write_clock"]:
            require(g["write_clock"] not in ("_",g["value"]) and field[w[1]][0] == "u64",
                    "expected a named UInt64 clock binding")
            value = "now"
        elif "." in w[2] and w[2].split(".")[0] == g["value"]:
            value, kind = term(ast.parse(w[2], mode="eval").body, g["clock"])
            require(kind == field[w[1]][0], "scalar assignment type")
        else:
            value = constant(w[2], field[w[1]][0])
        writes.append((w[1], value))
    require(writes and len({n for n, _ in writes}) == len(writes), "duplicate or missing writes")
    # A snapshot is immutable. An event or later assignment may not
    # reference an already-written source field in this frontend subset.
    changed = {n for n, _ in writes}
    for _, value in writes:
        require(all(value != role+"."+aliases.get(n, n) for n in changed), "read after write requires snapshot materialization")
    updates = [f"{ref(name)} = {value}" for name, value in writes]
    args = [x.strip() for x in g["event"].split(",")]
    require(len(args) == 5 and args[0].isdecimal() and 0 <= int(args[0]) <= 255, "invalid event")
    for x in args[1:]:
        if x.startswith(g["value"]+"."):
            require(snapshot[x.split(".")[1]][0] not in changed, "event requires saved pre-state")
    event = [term(ast.parse(x, mode="eval").body, g["clock_event"])[0] for x in args]
    require(used == set(aliases), "unreferenced or missing ABI field alias")
    members = []
    cursor, gaps = 0, iter(profile["gaps"])
    for name, kind, at in fields:
        if name != "magic" and name not in aliases:
            continue
        if cursor < at:
            members.append((next(gaps), "opaque"+str(at-cursor)))
        members.append((aliases.get(name,name), kind))
        cursor = at+WIDTH[kind]
    if cursor < size:
        members.append((next(gaps), "opaque"+str(size-cursor)))
    require(next(gaps,None) is None and len({x for x,_ in members}) == len(members), "unexpected ABI gaps")
    return "\n".join([
        "program "+profile["program"], "checked integers", "input tag:u8",
        f"account {role} mut owned "+" ".join(f"{n}:{t}" for n,t in members),
        f"require tag == {args[0]} else {profile['instruction_error']}",
        f"require {role}.lamports != 0 else {profile['rent_error']}",
        f"require {role}.magic == {int.from_bytes(marker.encode('ascii'),'little')} else {numeric_constant(cs,magicerr)}",
        *guard_lines, "let now:u64 = clock_slot()", *compute_lines, *updates,
        "log64("+", ".join(event)+")", "accept", ""])


def lower(handler, record_source, constants, profile, *, dispatcher=None, linked_selector=None, support=None):
    # Dispatch on the accepted structural grammar, never on project or
    # selector names. A malformed key handler must not fall back to another.
    family = profile.get("family")
    require(family in (None, "record", "credit", "debit", "create-token", "flow", "indexed", "constructor", "guarded", "indexed-close", "lookup-debit", "tuple"), "unknown handler family")
    if family == "tuple":
        from port_tuple import lower_tuple
        require(dispatcher and support and linked_selector is None, "expected imports and dispatcher")
        return lower_tuple(handler,record_source,constants,profile,dispatcher,support)
    if family == "lookup-debit":
        from port_lookup import lower_lookup
        require(dispatcher and support and linked_selector is None, "expected lookup imports and dispatcher")
        return lower_lookup(handler,record_source,constants,profile,dispatcher,support)
    if family in ("debit", "guarded", "flow", "indexed"):
        from port_debit import lower_debit
        from port_guarded import lower_guarded
        from port_flow import lower_flow
        from port_indexed import lower_indexed
        require(dispatcher and support and linked_selector is None, "requires support and dispatcher")
        emit = {"debit":lower_debit,"guarded":lower_guarded,"flow":lower_flow,"indexed":lower_indexed}
        return emit[family](handler, record_source, constants, profile, dispatcher, support)
    require(support is None, "unexpected support module")
    if family == "indexed-close":
        from port_search import lower_search
        require(dispatcher and linked_selector is None, "expected standalone indexed reset")
        return lower_search(handler, record_source, constants, profile, dispatcher)
    if family == "constructor":
        from port_constructor import lower_constructor
        require(dispatcher and linked_selector is None, "expected standalone constructor")
        return lower_constructor(handler, record_source, constants, profile, dispatcher)
    if family == "create-token":
        from port_token_init import lower_token
        require(dispatcher and linked_selector is None, "expected standalone creation")
        return lower_token(handler,record_source,constants,profile,dispatcher)
    if family == "credit":
        from port_credit import lower_credit
        require(dispatcher and linked_selector is None, "expected a credit dispatcher")
        return lower_credit(handler,record_source,constants,profile,dispatcher)
    if family == "record":
        from port_records import lower_record
        require(dispatcher is not None, "record lifecycle requires a dispatcher")
        return lower_record(handler, record_source, constants, profile, dispatcher, linked_selector)
    require(linked_selector is None, "linked selector requires a record lifecycle")
    if dispatcher is not None:
        handler = attach_dispatcher(handler, dispatcher, constants)
    if "gaps" in profile:
        return lower_scalar(handler, record_source, constants, profile)
    return lower_key(handler, record_source, constants, profile)


def main():
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "project":
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import port_project
        return port_project.main(sys.argv[2:])
    if len(sys.argv) > 1 and sys.argv[1] == "kernel-effects":
        p = argparse.ArgumentParser(prog="port_cli kernel-effects",
                                    description="Extract typed SolanaM sequencing; no executable code generation")
        p.add_argument("graph",type=Path)
        p.add_argument("--selector",type=int)
        p.add_argument("--constructors",type=Path,help="constructor metadata from the same Lean export")
        p.add_argument("-o","--output",type=Path,required=True)
        args=p.parse_args(sys.argv[2:])
        here=Path(__file__).resolve().parent
        sys.path[:0]=[str(here),str(here/"lean_export")]
        from kernel_effects import plan
        from validate import check_graph
        from hashlib import sha256
        raw=args.graph.read_bytes()
        graph=json.loads(raw)
        check_graph(args.graph,{r["selector"] for r in graph["rows"]})
        result=plan(graph,args.selector)
        result["graph_sha256"]=sha256(raw).hexdigest()
        if args.constructors is not None:
            from kernel_values import bind_scalar_origins
            data=args.constructors.read_bytes()
            constructors=json.loads(data)
            for entry in result["entries"]:
                bind_scalar_origins(graph,constructors,entry)
            result["constructors_sha256"]=sha256(data).hexdigest()
        with args.output.open("x",encoding="utf8") as out:
            json.dump(result,out,indent=2)
            out.write("\n")
        return
    if len(sys.argv) > 1 and sys.argv[1] == "kernel-word":
        p = argparse.ArgumentParser(prog="port_cli kernel-word",
                                    description="Lower one elaborated pure UInt64 entry; not a Solana handler")
        p.add_argument("graph", type=Path)
        p.add_argument("--selector", type=int, required=True)
        p.add_argument("-o","--output", type=Path, required=True)
        args = p.parse_args(sys.argv[2:])
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        from kernel_word import lower as lower_word
        result = lower_word(json.loads(args.graph.read_text(encoding="utf8")), args.selector)
        with args.output.open("x", encoding="utf8", newline="\n") as out:
            out.write(result)
        return
    p = argparse.ArgumentParser(description=__doc__)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    p.add_argument("handler", type=Path)
    p.add_argument("--dispatcher", type=Path, help="separate Lean module with dsl_entry wrappers and rows")
    p.add_argument("--support",type=Path,help="imported Lean helper module for signed transfers")
    p.add_argument("--linked-selector", type=int, help="emit close body only for this already-dispatched opcode")
    p.add_argument("--records", required=True, type=Path)
    p.add_argument("--constants", required=True, type=Path)
    p.add_argument("--profile", required=True, type=Path)
    p.add_argument("-o", "--output", required=True, type=Path)
    args = p.parse_args()
    result = lower(*(x.read_text(encoding="utf8") for x in (args.handler, args.records, args.constants)),
                   json.loads(args.profile.read_text(encoding="utf8")),
                   dispatcher=args.dispatcher.read_text(encoding="utf8") if args.dispatcher else None,
                   support=args.support.read_text(encoding="utf8") if args.support else None,
                   linked_selector=args.linked_selector)
    with args.output.open("x", encoding="utf8", newline="\n") as out:
        out.write(result)


if __name__ == "__main__":
    main()
