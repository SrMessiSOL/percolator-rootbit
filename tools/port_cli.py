"""Strict first lowering of the LeanSVM Handler DSL to canonical Rootbit source.

Only the exact single-target, key-copy, clock-event form is implemented.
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
    matches = re.findall(r"(?m)^\s*def " + re.escape(key) + r"\s*:\s*UInt64\s*:=\s*([0-9_]+)\s*$", source)
    require(len(matches) == 1, "missing/ambiguous numeric constant: " + name)
    return int(matches[0].replace("_", ""))


def lower(handler, record_source, constants, profile):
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


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("handler", type=Path)
    p.add_argument("--records", required=True, type=Path)
    p.add_argument("--constants", required=True, type=Path)
    p.add_argument("--profile", required=True, type=Path)
    p.add_argument("-o", "--output", required=True, type=Path)
    args = p.parse_args()
    result = lower(*(x.read_text(encoding="utf8") for x in (args.handler, args.records, args.constants)),
                   json.loads(args.profile.read_text(encoding="utf8")))
    with args.output.open("x", encoding="utf8", newline="\n") as out:
        out.write(result)


if __name__ == "__main__":
    main()
