"""Complete two-pass PassedWalk emission from the checked plan and callbacks.

First bind and visit every matched account without a data write. Only after
the decision do we visit the same ordered group again, using the original
rows. Strictly increasing IDs ensure we never revisit a previously written
row, even if an earlier row was cleared. Finally sum the stored words in
all rows as specified by the Walk. No existing Rootbit program is read.
"""
import re

from port_cli import ID, WIDTH, clean, records, require
from port_records import identifier, shape_for_close
from port_walk import extract, one, parse_instances, namespace
from port_scalar_records import Records
from port_walk_views import view, write


def layout(types, profile, record):
    """Check every exposed byte against the packed Lean record."""
    _,_,fields,size = types[record]
    spec = profile["layout"][record]
    exposed = spec["fields"]
    require(exposed.keys().isdisjoint(spec["gaps"]), "ambiguous region")
    require("magic" not in exposed and "magic" not in spec["gaps"], "reserved marker")
    shape = shape_for_close(fields, size, 0, spec)
    physical = {}
    offset = 0
    for piece in shape.split():
        alias,kind = piece.split(":")
        require(identifier(alias) not in physical, "duplicate field alias")
        physical[alias] = (kind,offset)
        offset += int(kind[6:]) if kind.startswith("opaque") else WIDTH[kind]
    require(offset == size and physical.get("magic") == ("u32",0), "wrong record size or marker")
    for name,kind,at in fields:
        key = record+"."+name
        if key in profile["names"]:
            require(exposed.get(name) == profile["names"][key], "conflicting alias "+key)
        if name in exposed:
            require(physical.get(exposed[name]) == (kind,at), "wrong offset "+key)
    return shape


def localize(lines):
    """Alpha-rename loop locals only, leaving aggregate fields untouched."""
    names = {m[1] for line in lines if (m := re.match(fr"\s*(?:let|var|for) ({ID})\b",line))}
    def rename(m):
        name = m[0]
        return "look_"+name if name in names else name
    return [re.sub(fr"(?<![\w.]){ID}\b",rename,line) for line in lines]


def generate(handler, wrapper, dispatcher, record_source, constants, settle, portfolio, profile, instance):
    plan = extract(handler,wrapper,dispatcher,record_source,constants,settle,profile)
    src,cs,rules,library,schema = map(clean,(handler,constants,settle,portfolio,record_source))
    for caller,callee in ((src,library),(library,rules)):
        one(r"^import "+re.escape(namespace(callee))+r"\s*$",caller)
    # The decision's excess is lowered below as guarded subtraction.
    one(r"^@\[inline\] def excess \((\w+) (\w+) : UInt64\) : UInt64 := "
        r"if \2 ≤ \1 then \1 - \2 else 0\s*$",rules)
    w,instances = parse_instances(src)
    require(instance in instances, "unknown Walk instance")
    selected = [(tag,data) for tag,data in plan["selectors"].items() if data["instance"]==instance]
    require(len(selected)==1, "ambiguous Walk entry")
    tag,data = selected[0]
    blocks = data["blocks"]
    _,_,step,writer,more = instances[instance]
    types = records(schema)
    root,head,child = (w[key] for key in ("root","header","child"))
    names = profile["names"]
    a,b,c,table = [identifier(names[key]) for key in (root,head,child,"remaining")]
    first = identifier(profile["layout"][head]["fields"][w["first"]])
    lines = ["program walk_"+identifier(instance),"checked integers","input tag:u8",
             f"account {a} owned "+layout(types,profile,root),
             f"account {b} mut owned prefix "+layout(types,profile,head),
             f"account {table} remaining group {255-2} {c} owned "+layout(types,profile,child),
             *blocks["accounts_and_count"],f"var free:u64 = {b}.{first}",
             "var debt:u64 = 0","var spare:u64 = 0","var walk_slot:u64 = clock_slot()"]
    state = dict(a="free",b="debt",c="spare",d="walk_slot")
    for reading in (True,False):
        emit = Records([src,library,rules],cs,profile["errors"]["overflow"])
        emit.walk_constants = cs
        m,l = view(emit,src,w,types,profile)
        result = emit.call(w["look"] if reading else step,[state.copy(),m,l])
        require(isinstance(result,dict), "expected structured Walk result")
        # Snapshot the entire next state before stores or any transition:
        # a callback is allowed to permute the four carried words.
        changes = []
        for key,name in state.items():
            value = result[key if reading else w[key]]
            require(isinstance(value,str), "non-scalar Walk successor")
            if value != name:
                emit.lines.append(f"let next_{key}:u64 = {value}")
                changes.append(f"{name} = next_{key}")
        require(not any(re.match(fr"\s*(?:store\d+\(|{ID}\.{ID}\s*=(?!=))",line) for line in emit.lines),
                "callback wrote outside its Writes chain")
        if not reading:
            write(emit,src,w,profile,writer,more,result)
        emit.lines.extend(changes)
        loop = [f"for j in 0..len({table})",*blocks["lookup"],*blocks["key"],
                *("    "+line for line in emit.lines),"done"]
        if reading:
            lines.extend(localize(loop))
            lines.extend([*blocks["decide"],"spare = 0"])
            if data["spare_initial"]=="excess s.a s.b":
                lines.extend(["if free >= debt","    spare = free - debt","end"])
            else:
                require(data["spare_initial"]=="0","unsupported state initializer")
            lines.append("previous = 0")
        else:
            lines.extend(loop)
    final={"c":"spare","0":"0"}[data["final_state_store"][1]]
    lines.extend([*blocks["reduce"],*data["marker_writes"],f"{b}.{first} = {final}",*blocks["totals"],"accept",""])
    return tag, "\n".join(lines)
