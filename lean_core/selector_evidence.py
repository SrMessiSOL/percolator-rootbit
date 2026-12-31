"""Source-model promises plus exact linked store frames; not a full ELF proof.

The independent promise specifies accepted inputs, final fields and event
values on an authorized, correctly serialized fixed-account ABI with a
successful clock read. The canonical compiler verifies machine write
frames separately; admission and event equivalence at machine level remain
unproved. Neither unknown forms nor missing selectors are silently accepted.
"""
import argparse
import json
import re
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "tools"))
import integrated
from port_cli import clean, numeric_constant
import z3 as z
from rb.checks.promise_spec import align, expression


def prove(goal, label):
    s = z.SolverFor("QF_BV")
    s.set(timeout=12000)
    s.add(z.Not(goal))
    assert s.check() == z.unsat, label


def eq(a, b):
    x, y = align(a, b)
    return x == y


def source_model(src, contract):
    from rb.ir import encode_typed
    blob, _ = encode_typed(src)
    assert blob
    env, widths = {}, {}
    for line in src.splitlines():
        words = line.split()
        if words[0] not in ("input", "account"):
            continue
        account = words[1] if words[0] == "account" else None
        prefix = account+"." if account else ""
        if account:
            env[prefix+"lamports"] = z.BitVec(prefix+"lamports",64)
            env[prefix+"key"] = z.BitVec(prefix+"key",256)
        for item in words[2 if account else 1:]:
            if ":" not in item:
                continue
            name, typ = item.split(":")
            if typ.startswith("opaque"):
                continue
            assert typ in ("u8","u16","u32","u64","pubkey")
            bits = 256 if typ == "pubkey" else int(typ[1:])
            k = prefix+name
            env[k] = z.BitVec(k,bits)
            if account:
                widths[k] = bits
    env["clock"] = z.BitVec("clock",64)
    initial = env.copy()
    guard = z.BoolVal(True)
    written, event = set(), None
    accepts = 0

    def read(text, state):
        return expression(text, state)

    for line in src.splitlines():
        if line.startswith(("program ","checked integers","input ","account ")):
            continue
        if line.startswith("require "):
            cond, _, code = line[8:].rpartition(" else ")
            assert code.isdecimal() and event is None
            tested, valid = read(cond, env)
            prove(z.Implies(guard, valid), "defined guard")
            guard = z.And(guard, tested)
        elif line == "let now:u64 = clock_slot()":
            assert "now" not in env and event is None
            env["now"] = env["clock"]
        elif line.startswith("log64(") and line.endswith(")"):
            assert event is None
            event = [read(x.strip(), env) for x in line[6:-1].split(",")]
            assert len(event) == 5
        elif line == "accept":
            accepts += 1
        else:
            target, sep, rhs = line.partition(" = ")
            assert sep and target in widths and target not in written and event is None
            value, valid = read(rhs, env)
            bits = widths[target]
            maximum = z.BitVecVal(2**bits-1,bits)
            v, m = align(value,maximum)
            prove(z.Implies(guard,z.And(valid,z.ULE(v,m))), "defined checked write")
            if value.size() > bits:
                value = z.Extract(bits-1,0,value)
            elif value.size() < bits:
                value = z.ZeroExt(bits-value.size(),value)
            env[target] = value
            written.add(target)
    assert accepts == 1 and src.splitlines()[-1] == "accept" and event is not None
    assert written == contract["set"].keys(), "source write frame differs from promise"
    allowed = []
    for text in contract["allow"]:
        val, defined = read(text,initial)
        # All promise preconditions here use total mathematical operations.
        prove(defined, "independent promise defined")
        allowed.append(val)
    expected_guard = z.And(*allowed)
    witness = z.Solver()
    witness.add(expected_guard)
    assert witness.check() == z.sat, "vacuous contract"
    prove(guard == expected_guard, "source admission")
    for field in widths:
        rhs = contract["set"].get(field,field)
        expected, valid = read(rhs,initial)
        prove(z.Implies(guard,z.And(valid,eq(env[field],expected))), "source state effect")
    for (value, valid), rhs in zip(event,contract["event"],strict=True):
        expected, ok = read(rhs,initial)
        prove(z.Implies(guard,z.And(valid,ok,eq(value,expected))), "source event effect")
    return ["OnlyIf","Works","Effect","Event"]


def selector_rows(lean, *, current=False):
    source = clean((lean/"Percolator/Core/Program.lean").read_text(encoding="utf8"))
    constants = clean((lean/"Percolator/Layout.lean").read_text(encoding="utf8"))
    body = re.search(r"def rows : OpcodeRows :=\s*\[(.*?)\]\s*def program",source,re.S)
    assert body
    pairs = re.findall(r"\(IxOp\.(\w+),\s*([\w.]+)\)",body[1])
    assert re.sub(r"\(IxOp\.\w+,\s*[\w.]+\)", "", body[1]).replace(",","").strip() == ""
    rows = {numeric_constant(constants,op):dict(operation=op,entry=entry) for op,entry in pairs}
    expected = integrated.SELECTORS | ({27} if current else set())
    assert len(rows) == len(pairs) == len(expected) and set(rows) == expected
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean",type=Path)
    p.add_argument("report",type=Path)
    p.add_argument("generated",type=Path)
    args = p.parse_args()
    rows = selector_rows(args.lean)
    contracts = json.loads((HERE/"port-promises.json").read_text())
    for number, contract in contracts.items():
        source = (HERE/contract["file"]).read_text(encoding="utf8")
        generated = (args.generated/("generated-"+contract["file"].replace("_","-"))).read_text(encoding="utf8")
        assert source == generated
        claims = source_model(generated, contract)
        rows[int(number)].update(automatically_lowered=True, source_model=claims,
                                source_sha256=sha256(generated.encode()).hexdigest())
    # The project has already been re-linked and checked byte for byte.
    # Keep source generation and independent semantic proofs separate.
    project = args.report/"project"
    manifest = json.loads((project/"inventory.json").read_text())
    assert {int(k) for k in manifest["selectors"]} == set(rows)
    from rb import ir
    routes, options = integrated.plan()
    for tag,row in rows.items():
        item = manifest["selectors"][str(tag)]
        assert item["entry"] == row["entry"]
        if not item["generated"]:
            assert str(tag) not in contracts
            continue
        raw = (project/item["output"]).read_bytes()
        assert sha256(raw).hexdigest() == item["source_sha256"]
        original, = [s for t,s in routes if t == tag]
        assert ir.encode_typed(raw.decode())[0] == ir.encode_typed(original)[0]
        row.update(automatically_lowered=True, source_sha256=item["source_sha256"],
                   linked_only=item["linked_only"], handler_sha256=item["handler_sha256"])
    # Negative control against a synthetic independent contract. A wrong
    # expected assignment must be rejected, independent of code generation.
    sample = """program sample
checked integers
input tag:u8
account cabinet mut owned value:u64
require tag == 1 else 30
cabinet.value = 7
let now:u64 = clock_slot()
log64(1, now, 0, 0, 0)
accept
"""
    contract = dict(allow=["tag == 1"],set={"cabinet.value":"7"},event=["1","clock","0","0","0"])
    source_model(sample,contract)
    contract["set"]["cabinet.value"] = "8"
    try:
        source_model(sample,contract)
    except AssertionError as err:
        assert str(err) == "source state effect"
    else:
        raise AssertionError("incorrect independent promise passed")
    options["field_ranges"] = True
    image = (args.report/"field-core.elf").read_bytes()
    checked = integrated.check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
    assert checked["elf_sha256"] == sha256(image).hexdigest()
    for tag,row in rows.items():
        handlers = [h for h in checked["handlers"] if tag in h["selectors"]]
        assert handlers
        row.setdefault("automatically_lowered",False)
        row.setdefault("source_model",[])
        row["full_elf_semantics_certified"] = False
        row["linked_variants"] = [dict(ir_sha256=h["ir_sha256"],start=h["start"],size=h["size"],
             fixed_fields=len(h["direct_fields"] or []),dynamic_sites=len(h["sites"]),scalar_reads=len(h["scalar_reads"] or []),
             fixed_close=h["fixed_close"] is not None) for h in handlers]
        if str(tag) in contracts:
            h, = handlers
            actual = [(f["account"],f["field"],f["offset"],f["width"]) for f in h["direct_fields"]]
            assert actual == [tuple(x) for x in contracts[str(tag)]["frame"]]
            assert not h["sites"] and not h["group_passes"], "unexpected dynamic effects"
            row["independent_fixed_write_frame"] = actual
    result = dict(scope=__doc__,elf_sha256=checked["elf_sha256"],selectors=rows)
    (args.report/"selector-evidence.json").write_text(json.dumps(result,indent=2)+"\n")
    print("23 selector rows bound to exact linked ELF", checked["elf_sha256"])
    print(sum(x["automatically_lowered"] for x in rows.values()), "generated routes,",
          sum(len(x["source_model"]) for x in rows.values()), "source-model obligations in this report,",
          len(contracts), "independent fixed-write frames")
    print("0 complete ELF semantic certificates claimed")


if __name__ == "__main__":
    main()
