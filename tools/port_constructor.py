"""Closed LeanSVM grammar for two-record allocation and a monotonically updated parent.

A profile names physical fields and maps runtime errors. The argument
offsets, arithmetic helpers, guards, constructor and event come from Lean.
Only pure single-argument scalar helpers and fixed packed records are accepted.
"""
import re

from port_cli import ID, WIDTH, clean, dispatch_target, numeric_constant, records, require


def identifier(s):
    require(re.fullmatch(ID, s), "expected an identifier")
    return s


def number(cs, key):
    if re.fullmatch(r"0x[0-9a-fA-F]+|[0-9_]+", key):
        value = int(key.replace("_",""), 16 if key.startswith("0x") else 10)
        require(0 <= value < 2**64, "constant outside scalar width")
        return value
    identifier(key)
    values = re.findall(r"(?m)^\s*def "+key+r"\s*:\s*UInt(?:8|16|32|64)\s*:=\s*(0x[\da-fA-F]+|[\d_]+)\s*$", cs)
    require(len(values) == 1, "unknown or ambiguous constant " + key)
    return number(cs, values[0])


class Scalar:
    precedence = {"||":1, "&&":2, "==":3, "<=":3, "<":3, ">=":3, ">":3,
                  "&&&":4, ">>>":5, "+":6, "*":7, "/":7}
    token = re.compile(r"\w+(?:\.\w+)*|>>>|&&&|&&|\|\||==|<=|>=|[<>+*/()]")

    def __init__(self, text, names, functions, cs):
        self.words = self.token.findall(text)
        require("".join(self.words) == "".join(text.split()), "unsupported scalar syntax")
        self.names, self.functions, self.cs = names, functions, cs
        self.index = 0

    def peek(self):
        return self.words[self.index] if self.index < len(self.words) else ""

    def pop(self):
        value = self.peek()
        require(value, "missing operand")
        self.index += 1
        return value

    def term(self, limit=0):
        name = self.pop()
        if name == "(":
            out = self.term()
            require(self.pop() == ")", "unmatched parenthesis")
        elif name in self.functions:
            arg = self.term(8)
            formal, body, bindings = self.functions[name]
            if body is None:
                out = ("present", arg)
            else:
                out = Scalar(body, {formal:arg}, bindings, self.cs).parse()
        elif name in self.names:
            out = self.names[name]
        else:
            out = number(self.cs, name)
        while self.precedence.get(self.peek(), -1) >= limit:
            op = self.pop()
            out = (op, out, self.term(self.precedence[op]+1))
        return out

    def parse(self):
        out = self.term()
        require(not self.peek(), "trailing scalar tokens")
        return out


def render(t, rank=0):
    if not isinstance(t, tuple):
        return str(t)
    op, a, b = t
    if op == "&&&":
        require(isinstance(b, int) and b > 0 and not (b & (b+1)), "expected low-bit mask")
        return "("+render(a)+") % "+str(b+1)
    if op == ">>>":
        require(isinstance(b, int) and 0 <= b < 64, "invalid shift")
        return render(a, 8)+" / "+str(1 << b)
    require(op in ("+", "*", "/"), "unsupported arithmetic expression")
    p = Scalar.precedence[op]
    rhs = p if isinstance(b,tuple) and b[0] == op and op == "*" and b[1] == b[2] and isinstance(a,int) and a>0 else p+1
    result = f"{render(a,p)} {op} {render(b,rhs)}"
    return "("+result+")" if p < rank else result


def condition(t, keys, invert=False):
    if t[0] == "present":
        require(t[1] in keys, "key has no stable record binding")
        role, field, offset = keys[t[1]]
        return f"is_zero({role}, {offset}, 32) == {int(invert)}"
    op, a, b = t
    if isinstance(a, int) and op in ("<", "<="):
        op, a, b = { "<":">", "<=":">=" }[op], b, a
    neg = {"==":"!=", "<":">=", "<=":">", ">":"<=", ">=":"<"}
    require(op in neg, "expected scalar constraint")
    return render(a)+" "+(neg[op] if invert else op)+" "+render(b)


def constraints(text, helpers, bindings, keys, cs):
    functions = {}
    for snippet in re.split(r" (?=@\[inline\] def )", helpers):
        parsed = re.fullmatch(r"@\[inline\] def (\w+) \((\w+) : (\w+)\) : (\w+) := (.+)", snippet)
        require(parsed, "unparsed helper")
        name, arg, kind, ret, body = parsed.groups()
        require(name not in functions, "duplicate helper")
        if (kind,ret) == ("Pubkey","Bool"):
            require(body == f"!({arg} == Pubkey.zero)", "unknown key predicate")
            body = None
        else:
            require((kind,ret) == ("UInt64","UInt64"), "unknown scalar helper")
            render(Scalar(body, {arg:arg}, functions, cs).parse())
        functions[name] = (arg, body, functions.copy())
    lines, staged, pending = [], set(), []
    def stage(tree):
        if not isinstance(tree, tuple):
            return []
        if tree[0] == "present":
            return [tree[1]]
        return stage(tree[1]) + stage(tree[2])

    clauses = []
    for line in re.split(r" (?=Scalar\.require |let )", text):
        if m := re.fullmatch(r"let (\w+) := (.*)", line):
            name = identifier(m[1])
            require(name not in bindings, "duplicate local")
            tree = Scalar(m[2], bindings, functions, cs).parse()
            clauses.append((name, tree, None))
            bindings[name] = name
        else:
            m = re.fullmatch(r"Scalar\.require \((.+)\) ([\w.]+)", line)
            require(m, "unexpected validation statement")
            clauses.append((None, Scalar(m[1], bindings, functions, cs).parse(), numeric_constant(cs, m[2])))
    key_reads = [key for _, tree, _ in clauses for key in stage(tree)]
    require(set(key_reads) <= set(keys), "key not copied into target")
    def checks(tree, error, indent=""):
        require(isinstance(tree, tuple), "expected a boolean expression")
        if tree[0] == "&&":
            checks(tree[1], error, indent)
            checks(tree[2], error, indent)
        elif tree[0] == "||":
            lines.append(indent+"if "+condition(tree[1], keys, True))
            lines.extend(indent+"    "+item for item in pending)
            pending.clear()
            checks(tree[2], error, indent+"    ")
            lines.append(indent+"end")
        else:
            lines.append(indent+"require "+condition(tree, keys)+" else "+str(error))
    def uses(tree, name):
        if isinstance(tree, tuple):
            return any(uses(t, name) for t in tree[1:])
        return tree == name

    for i, (name, tree, err) in enumerate(clauses):
        if name:
            local = f"let {name}:u64 = {render(tree)}"
            # Sink a total bit-field extraction into its only guarded use.
            if isinstance(tree, tuple) and tree[0]=="&&&":
                follow = clauses[i+1][1] if i+1 < len(clauses) else None
                require(isinstance(follow,tuple) and follow[0]=="||" and
                        not uses(follow[1],name) and uses(follow[2],name) and
                        not any(uses(t,name) for _,t,_ in clauses[i+2:]), "escaping local")
                pending.append(local)
            else:
                lines.append(local)
        else:
            if stage(tree) and not staged:
                for key in sorted(set(key_reads), key=lambda k: keys[k][2]):
                    role, field, _ = keys[key]
                    lines.append(f"{role}.{field} = {key}")
                    staged.add(field)
            checks(tree, err)
    require(not pending, "unused conditional local")
    return lines, staged

# The query, target spec, compute and writes must refer to the same binders.
# Require full consumption, including the fields constructor and its helper.
FORM = re.compile(" ".join(r"""
accounts (?P<group>\w+) := (?P<a>\w+), (?P<b>\w+), (?P<c>\w+), (?P<d>\w+)
structure (?P<args>\w+) where (?P<decl>.+?) structure (?P<seen>\w+) where
(?P<params>\w+) : (?P=args) (?P<serial>\w+) : UInt64 \((?P<parentKey>\w+) (?P<otherKey>\w+) : Pubkey\)
(?P<helpers>.+?) @\[inline\] def (?P<validate>\w+) \((?P<arg>\w+) : (?P=args)\) : Scalar Unit := do
(?P<checks>.+?) @\[inline\] def (?P<make>\w+) \((?P<snapshot>\w+) : (?P=seen)\) \((?P<clock>\w+) : UInt64\) : Rec\.(?P<child>\w+) :=
let (?P<values>\w+) := (?P=snapshot)\.(?P=params) \{ (?P<assign>.+?) \}
@\[inline\] def (?P<spec>\w+) : AccountSpec \(Fin (?P=group)\.count\) where writable := true signer := true owner := \.program
minSize := Rec\.(?P=child)\.size exactSize := some Rec\.(?P=child)\.size tag := some \(0, 0\) errTag := Err\.accountAlreadyInitialized
open (?P=group) in @\[inline\] def (?P<handler>\w+) \(_ : UInt64\) : Handler 2 \(Fin (?P=group)\.count\) (?P<size>\d+) (?P=seen) UInt64 where
targets := fun i => if i = 0 then (?P=a) else (?P=b) specs := \[\((?P=a), (?P<parent>\w+)\.account \{ writable := true \}\), \((?P=b), (?P=spec)\)\]
distinct := \[\((?P=a), (?P=b)\), \((?P=b), (?P=a)\)\] errAlias := (?P<alias>[\w.]+) read := do
check \(\(← ixLen\) == (?P=size)\) Err\.invalidInstructionData
check \(← same \((?P=parent)\.q\.(?P<link>\w+) (?P=a)\) \(\.account (?P=c)\)\) (?P<mismatch>[\w.]+)
let (?P<input>\w+) : (?P=args) := \{ (?P<read>.+?) \} let (?P<num>\w+) ← (?P=parent)\.q\.(?P<counter>\w+) (?P=a)
check \(0 < (?P=num)\) (?P<invalid>[\w.]+) return ⟨(?P=input), (?P=num), ← readKey (?P=a), ← readKey (?P=d)⟩
compute := fun (?P<v>\w+) _ => do (?P=validate) (?P=v)\.(?P=params) Scalar\.add (?P=v)\.(?P=serial) (?P<inc>\d+)
fields := fun i (?P<s>\w+) (?P<t>\w+) (?P<next>\w+) => if i = 0 then (?P=parent)\.set \[\.(?P=counter) (?P=next)\] else Rec\.(?P=child)\.init \((?P=make) (?P=s) (?P=t)\)
event := fun (?P<e>\w+) (?P<time>\w+) _ => ⟨(?P<opcode>[\w.]+)\.toUInt64, (?P=time), (?P=e)\.(?P=serial), 0, 0⟩
""".strip().splitlines()))


def rows(text, pattern):
    parts = re.split(r",? (?=\w+ := )", text)
    result = {}
    for part in parts:
        m = re.fullmatch(pattern, part)
        require(m and m[1] not in result, "invalid or duplicate field: "+part)
        result[m[1]] = m.groups()[1:]
    return result


def lower_constructor(handler, record_source, constants, profile, dispatcher):
    src, wrapper, tag = dispatch_target(handler, dispatcher, constants)
    pos = re.search(r"(?m)^accounts ", src)
    require(pos and len(re.findall(r"(?m)^accounts ", src)) == 1, "expected one account group")
    m = FORM.fullmatch(" ".join(src[pos.start():].split()))
    require(m, "unsupported allocation handler")
    g, rs, cs = m.groupdict(), records(clean(record_source)), clean(constants)
    err = profile["errors"]
    require(wrapper[3] == g["handler"] and wrapper[4] == g["alias"] and
            numeric_constant(cs, g["alias"]) == err["alias"] and numeric_constant(cs, g["opcode"]) == tag,
            "wrapper mismatch")
    roles = [g[k] for k in ("a", "b", "c", "d")]
    require(len(set(roles)) == 4 and set(roles) == set(profile["roles"]), "role mismatch")
    a,b,c,d = [identifier(profile["roles"][r]) for r in roles]
    require(len({a,b,c,d}) == 4, "role collision")
    def alias(n):
        return identifier(profile["fields"].get(n,n))
    def marker(symbol):
        return int.from_bytes(symbol.encode("ascii"),"little")
    parent, invalid, layout, size = rs[g["parent"]]
    child, _, fields, length = rs[g["child"]]
    require(parent and child and 0 < int(g["inc"]) < 2**64, "missing marker or counter step")
    # A parent header may pack unreferenced one- and two-byte fields.
    visible = [(n,k,pos) for n,k,pos in layout if k in ("u64","pubkey") or n=="magic"]
    require({n:k for n,k,_ in visible}.get(g["counter"])=="u64"
            and {n:k for n,k,_ in visible}.get(g["link"])=="pubkey", "parent record")
    parent_fields, cursor = [], 0
    for name,kind,at in visible:
        if at > cursor:
            require(at-cursor==4, "unsupported parent padding")
            parent_fields.append(identifier(profile["padding"])+":u32")
        parent_fields.append(alias(name)+":"+kind)
        cursor = at+WIDTH[kind]
    require(cursor==size, "parent tail")
    decl = {}
    remaining = g["decl"]
    while remaining:
        group = re.match(r"(?:\((\w+(?: \w+)*) : (UInt64|Pubkey)\)|(\w+) : (UInt64|Pubkey))(?: |$)", remaining)
        require(group, "unsupported argument declaration")
        names, typ = group[1] or group[3], group[2] or group[4]
        remaining = remaining[group.end():]
        for n in names.split():
            require(n not in decl, "duplicate argument")
            decl[n] = {"UInt64":"u64","Pubkey":"pubkey"}[typ]
    read = rows(g["read"],r"(\w+) := ← (arg|argPubkey) (\d+)")
    require(decl.keys() == read.keys(), "argument record mismatch")
    inputs, cursor = [], 1
    for name, (expr, at) in sorted(read.items(), key=lambda item:int(item[1][1])):
        kind = decl[name]
        require(int(at)==cursor and (expr=="arg")==(kind=="u64"), "argument offset or type")
        inputs.append(alias(name)+":"+kind)
        cursor += WIDTH[kind]
    require(cursor==int(g["size"]), "incorrect input width")
    assigns = rows(g["assign"],r"(\w+) := ([\w.]+)")
    require(set(assigns)=={n for n,_,_ in fields if n!="magic"}, "incomplete record")
    env = {g["snapshot"]+"."+g["serial"]:g["num"], g["snapshot"]+"."+g["parentKey"]:a+".key",
           g["snapshot"]+"."+g["otherKey"]:d+".key",g["clock"]:"now"}
    env.update({g["values"]+"."+n:alias(n) for n in decl})
    writes, keys = [], {}
    for name, kind, at in fields:
        if name=="magic":
            value = str(marker(child))
        else:
            expr, = assigns[name]
            cast = re.fullmatch(r"([\w.]+)\.toUInt(8|16|32|64)",expr)
            if cast:
                require(kind=="u"+cast[2], "invalid cast")
                value = kind+"("+env[cast[1]]+")"
            else:
                value = env[expr] if expr in env else str(number(cs,expr))
        if kind=="pubkey" and value in {alias(n) for n in decl if decl[n]=="pubkey"}:
            require(value not in keys, "ambiguous key copy")
            keys[value] = b, alias(name), at
        writes.append((alias(name), kind, value))
    guards, staged = constraints(g["checks"], g["helpers"],
                                 {g["arg"]+"."+n:alias(n) for n in decl}, keys, cs)

    # Merge consecutive literal zero u64 initializers into a bounded region.
    parts, updates, i = [], [], 0
    while i < len(writes):
        name, kind, value = writes[i]
        end = i
        while end < len(writes) and writes[end][1:]==("u64","0"):
            end += 1
        if end-i >= 3:
            region = identifier(profile["zero_region"])
            parts.append(f"{region}:opaque{8*(end-i)}")
            updates.extend([f"for word in 0..{end-i}",f"    store64({b}.{region}, word * 8, 0)","done"])
            i = end
        else:
            parts.append(name+":"+kind)
            if name not in staged:
                updates.append(f"{b}.{name} = {value}")
            i += 1
    for group in (parts, parent_fields, inputs):
        require(len({p.split(":")[0] for p in group})==len(group), "physical alias collision")
    counter, serial, step = alias(g["counter"]), g["num"], int(g["inc"])
    check = f"{serial} < {2**64-1}" if step==1 else f"{serial} <= {2**64-1-step}"
    return "\n".join([
        "program "+identifier(profile["program"]), "checked integers","input tag:u8 "+" ".join(inputs),
        f"account {a} mut owned "+" ".join(parent_fields),
        f"account {b} signer mut owned "+" ".join(parts), f"account {c}", f"account {d}",
        f"require tag == {tag} else {err['instruction']}",
        f"require {a}.lamports != 0 else {err['rent']}",
        f"require {a}.magic == {marker(parent)} else {numeric_constant(cs,invalid)}",
        f"require {b}.lamports != 0 else {err['rent']}", f"require {b}.magic == 0 else {err['used']}",
        f"require {a}.{alias(g['link'])} == {c}.key else {numeric_constant(cs,g['mismatch'])}",
        f"let {serial}:u64 = {a}.{counter}", f"require {serial} > 0 else {numeric_constant(cs,g['invalid'])}",
        *guards, f"require {check} else {err['overflow']}", "let now:u64 = clock_slot()",
        f"{a}.{counter} = {serial} + {step}", *updates, f"log64({tag}, now, {serial}, 0, 0)", "accept",""])
