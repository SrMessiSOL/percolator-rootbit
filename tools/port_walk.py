"""Extract a LeanSVM PassedWalk plan and generate only its independent blocks.

A Walk carries four words through user-defined callbacks. Those callbacks
are opaque here. This IR cannot be used as a complete program. It binds
the concrete ABI and exposes the callback boundaries for later lowering.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from port_cli import clean, records, require, numeric_constant
from port_project import rows
from port_records import extent, marked, identifier


def one(pattern, source):
    matches = list(re.finditer(pattern, source, re.M))
    require(len(matches) == 1, "ambiguous or unsupported declaration: "+pattern)
    return matches[0]


def namespace(source):
    name = one(r"^namespace ([\w.]+)\s*$", source)[1]
    one(r"^end "+re.escape(name)+r"\s*\Z", source)
    return name


# Two fixed accounts and a checked, ordered set of writable accounts. A
# packed array in the second fixed account identifies each passed object.
WALK = re.compile(" ".join(r"""
@\[reducible, inline\] def (?P<walk>\w+) \(len : UInt64\) \(check_ : Query \(Fin 2\) len\.toNat Unit\) \(decide_ : State → Scalar State\)
\(compute : State → (?P<snap>\w+) → (?P<item>\w+) → Scalar (?P<out>\w+)\) \(marketWords : (?P=out) → Writes\)(?P<finish> \(capital : State → UInt64\) \(mark : State → Writes → Writes\))? :
Walk 2 len Rec\.(?P<child>\w+)\.size\.toNat Rec\.(?P<row>\w+)\.size\.toNat UInt64 (?P=snap) (?P=item) (?P=out) where
specs := \[\(0, Rec\.(?P<root>\w+)\.account \{\}\), \(1, Rec\.(?P<header>\w+)\.accountOf Rec\.(?P=header)\.accountSize \{ writable := true \}\)\]
passed := Rec\.(?P=child)\.account \{ writable := true \}
backRefs := \[\(Rec\.(?P=child)\.(?P<link>\w+)Off, 0\)\]
table := \{ acc := 1, first := Rec\.(?P=header)\.size, size := Rec\.(?P=row)\.size, count := (?P<count>\w+), used := Rec\.(?P=row)\.(?P<used>\w+)Off
id := Rec\.(?P=row)\.(?P<id>\w+)Off, key := Rec\.(?P=row)\.(?P<key>\w+)Off, accId := Rec\.(?P=child)\.(?P<accId>\w+)Off \}
max := (?P=count)
read := do check \(← same \(\.field 1 Rec\.(?P=header)\.(?P<ref>\w+)Off\) \(\.account 0\)\) (?P<mismatch>[\w.]+)
check_ word 1 Rec\.(?P=header)\.(?P<first>\w+)Off
start free slot := ⟨free, 0, 0, slot⟩
look := \{ row := (?P<rowView>\w+), acc := (?P<accView>\w+), compute := (?P<look>\w+) \}
decide _ := decide_
step := \{ row := (?P=rowView), acc := (?P=accView), compute, next := fun w => ⟨w\.(?P<a>\w+), w\.(?P<b>\w+), w\.(?P<c>\w+), w\.(?P<d>\w+)⟩
accWords := marketWords, recWords := (?P<recWords>\w+), clear := \(·\.(?P<clear>\w+)\) \}
sums := \[(?P<sums>[\w., ]+)\] finish
\| _, s, \[(?P<args>[\w, ]+)\] => (?P<stores>.+?) \.nil
\| _, _, _ => \.nil
errRecord := (?P<recordErr>[\w.]+) errKey := (?P<keyErr>[\w.]+) errOrder := (?P<orderErr>[\w.]+) errCount := (?P<countErr>[\w.]+)
""".strip().splitlines()))

INSTANCE = re.compile(
    r"def (\w+) := (\w+) 1 \(do check \(\(← ixLen\) == 1\) Err\.invalidInstructionData\) "
    r"\(fun s => do Scalar\.require \(([^()]+)\) ([\w.]+) return \{ s with c := excess s\.a s\.b \}\) "
    r"(\w+) fun w => (\w+) w (?:\.nil|\((\w+) w\))")


WITH_FINISH = re.compile(
    r"def (\w+) := (\w+) 1 \(do check \(\(← ixLen\) == 1\) Err\.invalidInstructionData\) "
    r"\(fun s => do Scalar\.require \(([^()]+)\) ([\w.]+) return \{ s with c := (excess s\.a s\.b|0) \}\) "
    r"(\w+) \(fun w => (\w+) w (?:\.nil|\((\w+) w\))\) (\(·\.c\)|\(fun _ => 0\)) "
    r"(?:\(fun _ next => next\)|\(fun s next => condWrites \(s\.c != 0\) \(\.put 0 ([\w.]+) next\) next\))")


def parse_instances(src):
    tail = one(r"^@\[reducible, inline\] def .+?(?=\n)", src)
    decls = re.split(r"(?m)(?=^def |^end )", src[tail.start():])
    walk = WALK.fullmatch(" ".join(decls[0].split()))
    require(walk, "unsupported Walk body")
    instances = {}
    finishes = {}
    for decl in decls[1:-1]:
        m = (WITH_FINISH if walk["finish"] else INSTANCE).fullmatch(" ".join(decl.split()))
        require(m and m[2]==walk["walk"] and m[1] not in instances, "unsupported Walk instance")
        if walk["finish"]:
            instances[m[1]] = (m[3],m[4],m[6],m[7],m[8])
            finishes[m[1]] = (m[5],"c" if m[9]=="(·.c)" else "0",m[10])
        else:
            instances[m[1]] = m.groups()[2:]
            finishes[m[1]] = ("excess s.a s.b","c",None)
    require(instances, "missing Walk instances")
    return dict(walk.groupdict(),finishes=finishes), instances


def header_mark(schema,types,profile,head,account,word):
    """Decode a conditional upper u32 write over a previously validated marker."""
    if not word:
        return []
    from port_credit import header_reset
    prefix="Rec."+head+"."
    require(word.startswith(prefix),"wrong record in finish callback")
    record=re.escape(head)
    definition=one(r"^@\[inline\] def "+re.escape(word[4:])+r" : UInt64 := "+record+
                   r"\.(\w+) \|\|\| \(\((\d+) : UInt64\) <<< 32\)\s*(?=^@\[|^def |^svm_struct |^end )",schema)
    field=header_reset(schema,types,head,prefix+definition[1])
    fields=profile["layout"][head]["fields"]
    require(field in fields and int(definition[2])<2**32,"invalid finish marker value")
    return ["if spare != 0",f"    {account}.{identifier(fields[field])} = {int(definition[2])}","end"]


def bind(src, wrapper, program, constants, instances):
    name, module, parent = map(namespace, (src, wrapper, program))
    require(name in re.findall(r"^import ([\w.]+)", wrapper, re.M), "missing Walk import")
    one(r"^def program \(input : Ptr\) : SolanaM Unit :=\s*"
        r"unroll_entry \(dispatchRows rows Err\.invalidInstructionData input\)\s*(?=^def |^end )", program)
    opened = [parent]+[v for line in re.findall(r"^open ([\w. ]+)$", program, re.M)
                       for v in line.split()]
    entries = rows(program, constants)
    tags = {}
    for line in re.findall(r"^svm_passed_walk.*$", wrapper, re.M):
        m = re.fullmatch(r"svm_passed_walk (\w+) := "+re.escape(name)+r"\.(\w+)\s*",line)
        require(m and m[2] in instances and m[2] not in tags, "unexpected Walk wrapper")
        target = module+"."+m[1]+".entry"
        bound = [t for t,item in entries.items()
                 if target == item["entry"] or any(target == n+"."+item["entry"] for n in opened)]
        require(len(bound)==1 and bound[0] not in tags.values(), "dispatcher binding")
        tags[m[2]] = bound[0]
    require(tags.keys()==instances.keys(), "unbound Walk instance")
    return tags


def projections(src, w, field, profile, owner, width):
    """Compile scalar row views and a straight-line Writes chain.

    The alias binding to the enclosing callback stays an open obligation.
    'clear' is likewise an input from that callback, never inferred here.
    """
    def members(record):
        block = one(r"^structure "+record+r" where\s*([\s\S]*?)(?=^def |^structure )",src)
        body = " ".join(block[1].split())
        fields = {}
        while body:
            group = re.match(r"(?:\((\w+(?: \w+)*) : (UInt8|UInt64|Bool)\)|(\w+) : (UInt8|UInt64|Bool))(?: |$)",body)
            require(group, "unsupported projection field")
            for n in (group[1] or group[3]).split():
                require(n not in fields,"duplicate projection field")
                fields[n] = group[2] or group[4]
            body = body[group.end():]
        return fields
    row = w["row"]
    inputs = members(w["item"])
    outputs = members(w["out"])
    require(outputs.get(w["clear"])=="Bool" and all(outputs.get(w[k])=="UInt64" for k in "abcd"),
            "unsupported callback outputs")
    pattern = r"^def "+w["rowView"]+r" : View Rec\."+row+r"\.size\.toNat "+w["item"]+r" := do\s+return ⟨([^⟩]+)⟩\s*(?=^structure |^def )"
    values = re.split(r",\s*",one(pattern,src)[1])
    require(len(values)==len(inputs),"view arity")
    reads = []
    for (name,typ),value in zip(inputs.items(),values):
        m = re.fullmatch(r"← View\.u(8|64) Rec\."+row+r"\.(\w+)Off",value)
        require(m and typ=="UInt"+m[1],"unsupported view projection")
        kind = "u"+m[1]
        offset = field(row,m[2],kind)
        local,mutable = profile["inputs"][name]
        require(type(mutable) is bool,"invalid mutability")
        command = "var" if mutable else "let"
        # Rootbit exposes scalar loads as zero-extended words.
        reads.append(f"    {command} {identifier(local)}:u64 = load{m[1]}({owner}, base + {offset})")
    body = one(r"^def "+w["recWords"]+r" \((\w+) : "+w["out"]+r"\) : Writes :=\s*([\s\S]*?) \.nil\s*(?=^@|^def )",src)
    require(width%8==0,"unaligned row")
    stores = ["    if clear == 1", f"        for z in 0..{width//8}",
              f"            store64(tail({owner}), offset + z * 8, 0)", "        done", "    else"]
    written = set()
    for part in re.split(r"\s+<\|\s+",body[2]):
        m = re.fullmatch(r"\.put Rec\."+row+r"\.(\w+)Off "+body[1]+r"\.(\w+)",part)
        require(m and outputs.get(m[2])=="UInt64","unsupported write")
        offset = field(row,m[1],"u64")
        require(offset not in written,"duplicate write")
        written.add(offset)
        value = identifier(profile["outputs"][m[2]])
        stores.append(f"        store64(tail({owner}), offset + {offset}, {value})")
    return reads,stores+["    end"]


def extract(handler, wrapper, dispatcher, record_source, constants, support, profile):
    src, bridge, program, schema, cs, helpers = map(clean, (handler,wrapper,dispatcher,record_source,constants,support))
    w, instances = parse_instances(src)
    tags = bind(src, bridge, program, cs, instances)
    types = records(schema)
    root,head,row,child = (w[n] for n in ("root","header","row","child"))
    require(len({root,head,row,child})==4 and all(n in types for n in (root,head,row,child)),
            "missing or repeated record")
    element, count, span = extent(schema, types, cs, head)
    require(element==row and count==numeric_constant(cs,w["count"]) and count<=253, "array extent")
    require(not types[row][0], "marked array elements are unsupported")
    h, width = types[head][3], types[row][3]
    most = one(r"^@\[inline\] def most : UInt64 := (0x[\da-fA-F]+|\d+)\s*$", helpers)
    require(int(most[1],0)==2**64-1, "unsupported saturation bound")

    def field(record, key, kind):
        candidates = [at for n,k,at in types[record][2] if n==key and k==kind]
        require(len(candidates)==1, "wrong field type or missing field: "+record+"."+key)
        return candidates[0]

    def alias(n):
        require(n in profile["names"], "missing physical alias "+n)
        return identifier(profile["names"][n])
    errors = profile["errors"]
    require(all(type(code) is int and 0<=code<2**32 for code in errors.values()), "invalid mapped code")
    table, a, b, c = (alias(n) for n in ("remaining",root,head,child))
    require(len({table,a,b,c})==4, "role collision")
    def account(record, name, full=False):
        tag,err,_,_ = marked(types,record,cs)
        lines = [f"require {name}.lamports != 0 else {errors['rent']}"]
        if full:
            lines.append(f"require data_len({name}) == {h+span} else {errors['size']}")
        return lines+[f"require {name}.magic == {tag} else {err}"]
    for record,key,kind in [(head,"ref","pubkey"),(head,"first","u64"),(child,"link","pubkey"),(child,"accId","u64")]:
        field(record,w[key],kind)
    active = h+field(row,w["used"],"u8")
    number = h+field(row,w["id"],"u64")
    key = field(row,w["key"],"pubkey")
    mid = c+"."+alias(child+"."+w["accId"])
    def err(key):
        return numeric_constant(cs,w[key])
    args = w["args"].split(", ")
    sums = w["sums"].split(", ")
    require(len(args)==len(sums)>0 and len(set(args))==len(args), "sum arity")
    reads = {}
    for var, source in zip(args,sums):
        m = re.fullmatch("Rec\\."+row+r"\.(\w+)Off",source)
        require(m, "invalid sum column")
        at = h+field(row,m[1],"u64")
        require(at not in reads, "repeated sum column")
        names = profile["sums"].get(row+"."+m[1])
        require(names and len(names)==2, "missing accumulator names")
        reads[at] = (var,identifier(names[0]),identifier(names[1]))
    require(max(reads)-min(reads)==8*(len(reads)-1), "noncontiguous sums")
    require(len({name for _,acc,local in reads.values() for name in (acc,local)})==2*len(reads), "sum alias collision")
    total = {v:acc for v,acc,_ in reads.values()}
    stores = {}
    chain=w["stores"].split(" <| ")
    if w["finish"]:
        require(chain.pop(0)=="mark s","missing finish callback")
    for store in chain:
        m = re.fullmatch(r"\.put Rec\."+head+r"\.(\w+)Off ([\w.]+|\(capital s\))",store)
        require(m and m[1] not in stores, "invalid terminal store")
        field(head,m[1],"u64")
        stores[m[1]] = m[2]
    require(stores and list(stores.items())[0]==(w["first"],"(capital s)" if w["finish"] else "s.c")
            and list(stores.values())[1:]==args, "terminal write mapping")
    terminal = [
        *(f"var {acc}:u64 = 0" for acc in total.values()),
        f"for x in 0..{count}", f"    let pos:u64 = x * {width}",
        f"    if is_zero({b}, {min(reads)} + pos, {8*len(reads)}) == 0",
        *(f"        let {reads[at][2]}:u64 = load64({b}, {at} + pos)" for at in sorted(reads)),
        *(f"        require {acc} <= most - {local} else {errors['overflow']}" for _,acc,local in reads.values()),
        *(f"        {acc} = {acc} + {local}" for _,acc,local in reads.values()),
        "    end", "done"]
    outputs = [f"{b}.{alias(head+'.'+dest)} = {total[value]}" for dest,value in list(stores.items())[1:]]
    lookup = [
        *account(child,c), f"require {c}.{alias(child+'.'+w['link'])} == {a}.key else {errors['size']}",
        f"require {mid} > previous else {err('orderErr')}", f"previous = {mid}",
        f"var place:u64 = {count}", f"for i in 0..{count}", f"    if place == {count}",
        f"        if load8({b}, {active} + i * {width}) != 0",
        f"            if load64({b}, {number} + i * {width}) == {mid}",
        "                place = i", "            end","        end","    end","done",
        f"require place < {count} else {err('recordErr')}"]
    lookup = ["    "+line for line in lookup]
    row_reads,row_writes = projections(src,w,field,profile,b,width)
    results = {}
    for name,(pred,reason,step,writer,more) in instances.items():
        tag = tags[name]
        code = numeric_constant(cs,reason)
        initial,final,mark=w["finishes"][name]
        marking=header_mark(schema,types,profile,head,b,mark)
        if pred=="s.a < s.b":
            guard = [f"require free < debt else {code}"]
        elif pred=="s.a ≤ s.b" and w["finish"]:
            guard = [f"require free <= debt else {code}"]
        else:
            require(pred=="s.b ≤ s.a ∧ s.b ≠ most","unsupported Walk decision")
            guard = [f"require debt < most else {code}", f"require free >= debt else {code}"]
        callbacks = [w["accView"],w["look"],step,writer]
        if more:
            callbacks.append(more)
        for fn in callbacks:
            one(r"^def "+re.escape(fn)+r" ",src)
        blocks = {
            "accounts_and_count": [
                *account(root,a), *account(head,b,True), f"require tag == {tag} else {errors['instruction']}",
                f"require {b}.{alias(head+'.'+w['ref'])} == {a}.key else {err('mismatch')}",
                f"let most:u64 = {2**64-1}", "var active:u64 = 0", f"for h in 0..{count}",
                f"    if load8({b}, {active} + h * {width}) != 0", "        active = active + 1","    end","done",
                f"require len({table}) == active else {err('countErr')}","var previous:u64 = 0"],
            "lookup":lookup,
            "key":[f"    let offset:u64 = place * {width}", f"    let base:u64 = {h} + offset",
                   f"    require key_matches({b}, base + {key}, {c}) == 1 else {err('keyErr')}"],
            "row_reads":row_reads,
            "row_writes":row_writes,
            "decide":guard,
            "reduce":terminal,
            "totals":outputs,
        }
        results[tag] = dict(instance=name, generated=False, unresolved_callbacks=callbacks, blocks=blocks,
                            array=dict(first=h,count=count,stride=width,used=active-h,id=number-h,key=key),
                            state=[w[k] for k in "abcd"], clear=w["clear"], initial_field=w["first"],
                            spare_initial=initial,marker_writes=marking,final_state_store=[w["first"],final])
    return dict(complete=False, selectors=results,
                inputs=[sha256(s.encode()).hexdigest() for s in (handler,wrapper,dispatcher,record_source,constants,support)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ["handler","wrapper","dispatcher","records","constants","support","profile"]:
        parser.add_argument(k,type=Path)
    args = parser.parse_args()
    values = [p.read_text(encoding="utf8") for p in vars(args).values()]
    print(json.dumps(extract(*values[:-1],json.loads(values[-1])),indent=2))


if __name__ == "__main__":
    main()
