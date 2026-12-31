"""Certify the existing generated StartWindDown handler as a standalone ELF.

The independent promise comes from port-promises.json and the recorded
packed Core layout. The compiler's physical names only locate its fields;
their offsets, size, types and resulting state are independently checked.
No linked-dispatch, arbitrary CPI, or malformed loader layout proof.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

PIN = "449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"
MAGIC = 1347701581


def make_promise(generated_path, output_path):
    from rb import ir
    from rb.language import Program
    here = Path(__file__).resolve().parent
    source = generated_path.read_bytes()
    contract = json.loads((here/"port-promises.json").read_text())["14"]
    assert source == (here/contract["file"]).read_bytes()
    assert contract["allow"] == ["tag == 14","market.lamports != 0","market.magic == 1347701581",
                                 "market.status == 0","clock > market.last_slot + market.max_age"]
    assert contract["set"] == {"market.status":"1", "market.wind_down_slot":"clock"}
    assert contract["event"] == ["14","clock","market.last_slot","0","0"]
    program = Program(ir.encode(source.decode("utf8")))
    assert program.input_size == 1 and program.inputs == {"tag":(0,"u8")}
    name, = program.accounts
    assert name == "market"
    account = program.accounts[name]
    assert account.flags == {"mut","owned"} and account.size == 472
    fields = sorted((offset,kind,k) for k,(offset,kind) in account.fields.items())
    header = [(offset,kind,k) for offset,kind,k in fields if offset < 92]
    rest = [(offset,kind,k) for offset,kind,k in fields if offset >= 92]
    assert rest == [(92,"u8","status"),(93,"opaque259","rules"),(352,"u64","max_age"),
                    (360,"opaque16","pricing"),(376,"u64","last_slot"),(384,"opaque160","rest"),
                    (544,"u64","wind_down_slot"),(552,"opaque8","reserve")],rest
    # The source field magic:u32 is physically represented by four little
    # endian bytes (or a single u32 in a future compatible physical layout).
    if len(header) == 4:
        assert [(o,k) for o,k,_ in header] == [(88+i,"u8") for i in range(4)]
        magic_rules = [f"allow market.{name} == {b}" for (_,_,name),b in
                       zip(header,MAGIC.to_bytes(4,"little"),strict=True)]
    else:
        assert len(header) == 1 and header[0][:2] == (88,"u32")
        magic_rules = [f"allow market.{header[0][2]} == {MAGIC}"]
    output_path.mkdir(parents=True,exist_ok=False)
    generated = output_path/"start-wind-down.root"
    generated.write_bytes(source)
    promise = output_path/"start-wind-down.promise"
    keep = ["market."+n for _,k,n in fields if not k.startswith("opaque") and n not in {"status","wind_down_slot"}]
    rule = ["source "+generated.name,"input tag:u8",
            "account market mut owned "+" ".join(f"{n}:{k}" for _,k,n in fields),
            "clock success", "allow tag == 14","allow market.lamports != 0",*magic_rules,
            "allow market.status == 0","allow clock > market.last_slot + market.max_age",
            "set market.status = 1","set market.wind_down_slot = clock","keep "+" ".join(keep),
            "event 14; clock; market.last_slot; 0; 0",""]
    promise.write_text("\n".join(rule))
    return source, promise


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("compiler",type=Path)
    p.add_argument("generated",type=Path)
    p.add_argument("output",type=Path)
    args = p.parse_args()
    compiler = args.compiler.resolve()
    assert subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip() == PIN
    sys.path.insert(0,str(compiler))
    from rb import ir
    from rb.language import Program
    from rb.checks.promises import certify
    import rb
    assert compiler in Path(rb.__file__).resolve().parents
    source, promise = make_promise(args.generated, args.output)
    elf, report = certify(promise)
    assert report["claims"] == dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved"),report
    assert report["elf_sha256"] == sha256(elf).hexdigest()
    output = args.output/"start-wind-down.elf"
    output.write_bytes(elf)
    assert certify(promise,against=output)[1]["claims"] == report["claims"]
    result = dict(selector=14,compiler=PIN,source_sha256=sha256(source).hexdigest(),
                  standalone_elf=report,full_linked_elf_semantics_certified=False,
                  assumed_clock_success=True)
    (args.output/"selector14-standalone.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Selector 14 standalone ELF",report["elf_sha256"],report["claims"])
    print("Valid fixed account ABI and successful clock assumption; linked dispatcher not certified.")


if __name__ == "__main__":
    main()
