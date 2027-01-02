"""Decode the checked withdrawal predicate printed by the Rootbit frontend.

The separate Payout interpreter covers the account prefix, integer widths,
CPI and data writes. Here only the numeric guard is translated, on typed
values. The Lean theorem is about this expression at source level.
"""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from current_core import verify_image, UPSTREAM, require


def decode(text):
    lines = [s.strip() for s in text.splitlines() if s.strip()]
    start = next(i for i, s in enumerate(lines) if s.startswith("require amount "))
    require(lines.count("market.buffer = left") == 1, "missing buffer write")
    seq = iter(lines[start:lines.index("market.buffer = left")])

    def take(pattern):
        line = next(seq)
        result = re.fullmatch(pattern, line)
        require(result is not None, "unsupported guard: " + line)
        return result

    take(r"require amount > 0 else \d+")
    take(r"require amount <= market\.buffer else 108")
    take(r"let left:u64 = market\.buffer - amount")
    take(r"let max_value:u64 = 18446744073709551615")
    fields = {"market.longs":"m.oiLong", "market.shorts":"m.oiShort",
              "market.long_raw":"m.rawBasisLong", "market.short_raw":"m.rawBasisShort"}
    values = {"0":"0", "1":"1"}
    bit = []
    for i in range(1, 7):
        name, old = take(r"var (tmp\d+):u64 = (\w+)").groups()
        left, op, right = take(r"if ([\w.]+) (==|!=) ([01])").groups()
        new = take(re.escape(name) + r" = (\w+)")[1]
        take("end")
        require(name == "tmp"+str(i) and (left in fields or left in values), "bad operand")
        source = fields.get(left, left)
        sign = "=" if op == "==" else "≠"
        bit.append(f"  let {name} : Nat := if {source} {sign} {right} then {values[new]} else {values[old]}")
        values[name] = name
    final = take(r"require (tmp[1-6]) == 0 else 108")[1]
    bit.append("  " + final)
    take(r"var tmp7:u64 = market\.longs")
    take(r"if market\.longs <= market\.shorts")
    take(r"tmp7 = market\.shorts")
    take("end")
    for i, a, b, denom in ((8,"tmp7","market.mark",1000000),(10,"tmp9","market.min_buffer",10000)):
        take(re.escape(f"let tmp{i}:u128 = (u128({a}) * u128({b}) + {denom-1}) / {denom}"))
        take(re.escape(f"require tmp{i} <= u128(max_value) else 34"))
        take(re.escape(f"let tmp{i+1}:u64 = u64(tmp{i})"))
    take("require tmp11 <= left else 108")
    require(next(seq, None) is None, "unmodeled buffer clause")
    return "\n".join(bit)


def main(project):
    data = json.loads((project/"build.json").read_bytes())
    raw = (project/"payout_buffer.root").read_bytes()
    verify_image(data, (project/"program.elf").read_bytes())
    require(data["reference"] == UPSTREAM
            and data["bindings"]["25"]["source"] == sha256(raw).hexdigest(), "unbound withdrawal")
    template = (HERE/"CoreBuffer.lean.in").read_text(encoding="utf8")
    require(template.count("@FLAG@")==1, "invalid template")
    report = json.loads((project/"current-payout.json").read_bytes())
    require(report["reference"] == data["reference"] and report["compiler"] == data["compiler"]
            and report["elf_sha256"] == data["elf_sha256"] and report["status"] == "proved"
            and report["selectors"] == [9,21,25], "payout models for current project required")
    values = {"FLAG": decode(raw.decode())}
    for tag, name in (("9","payout_insurance.root"), ("21","claim_reward.root"), ("25","payout_buffer.root")):
        digest = sha256((project/name).read_bytes()).hexdigest()
        require(digest == report["source_sha256"][tag] == data["bindings"][tag]["source"],
                "mismatched payout source " + tag)
        authority, held = report["offsets"][tag]
        values.update({tag: digest, "auth"+tag: str(authority), "held"+tag: str(held)})
    body = re.sub(r"@(\w+)@", lambda m: values[m[1]], template)
    (project/"CoreBuffer.lean").write_text(body, encoding="utf8")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
