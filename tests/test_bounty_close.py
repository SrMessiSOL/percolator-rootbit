"""Strict opt-in generation and typed IR for the newly dispatched public close."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

import z3 as z

PORT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(PORT/"lean_core"), str(PORT/"tools")]
from port_cli import lower
from port_project import collect, digest
from project_candidate import CANDIDATE, derive


EXPECTED = """program close_emptied
checked integers
input tag:u8
account portfolio mut owned magic:u32 bankrupt:u8 flag1:u8 flag2:u8 flag3:u8 exchange:pubkey trader:pubkey matcher:pubkey capital:u64 locked:u64 maintenance:u64 initial:u64 positions:opaque768
account beneficiary mut
require portfolio.lamports != 0 else 31
require portfolio.magic == 1330398800 else 100
require portfolio.bankrupt == 1 else 119
require portfolio.flag1 == 0 else 119
require portfolio.flag2 == 0 else 119
require portfolio.flag3 == 0 else 119
require portfolio.capital == 0 else 119
require portfolio.locked == 0 else 119
require portfolio.maintenance == 0 else 119
require portfolio.initial == 0 else 119
for i in 0..8
    require load8(portfolio, 136 + i * 96) == 0 else 119
done
require beneficiary.lamports <= 18446744073709551615 - portfolio.lamports else 34
let now:u64 = clock_slot()
close(portfolio, beneficiary, public_bounty(portfolio.bankrupt))
log64(tag, now, 0, 0, 0)
accept
"""


def check_flag():
    # The exact expected statements above bind these four byte predicates.
    # Omitting any upper byte would admit values other than the u32 literal.
    bs = [z.BitVec(f"byte{i}", 8) for i in range(4)]
    expected = z.Concat(*reversed(bs)) == 1
    guards = [b == v for b, v in zip(bs, (1,0,0,0), strict=True)]
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=1500)
    assert solver.check(z.Xor(expected, z.And(*guards))) == z.unsat
    for i in range(4):
        assert solver.check(z.Not(expected), *(guards[:i]+guards[i+1:])) == z.sat


def mutations(args):
    def refuse(**changes):
        try:
            lower(**{**args, **changes})
        except ValueError:
            return
        raise AssertionError("accepted changed bounty declaration or policy")

    profile = args["profile"]
    refuse(profile={k:v for k,v in profile.items() if k!="public_bounty"})
    refuse(profile=dict(profile,signer=True))
    refuse(profile=dict(profile,entry="closePortfolio"))
    refuse(profile=dict(profile,public_bounty=None))
    refuse(linked_selector=19)
    for field, value in (("balances", ["capital"]), ("flag", "dex"), ("empty_byte", "side")):
        changed = deepcopy(profile)
        changed["public_bounty"][field] = value
        refuse(profile=changed)
    for old, new in (
        ("distinct := [(pfl, taker), (taker, pfl)]", ""),
        ("(taker, pfl)]", "(pfl, taker)]"),
        ("(taker, { writable := true })", "(taker, { signer := true, writable := true })"),
        ("(← Portfolio.q.bankrupt pfl) == 1", "(← Portfolio.q.bankrupt pfl) == 0"),
        ("(← Portfolio.q.bankrupt pfl) == 1", "(← Portfolio.q.bankrupt taker) == 1"),
        ("bankrupt pfl) == 1) PErr.nonzeroState", "bankrupt pfl) == 1) PErr.ownerMismatch"),
        ("(← Portfolio.q.totalIm pfl) == 0", "(← Portfolio.q.totalMm pfl) == 0"),
        ("(← Portfolio.q.capital pfl) == 0", "(← Portfolio.q.capital pfl) == 1"),
        ("Rec.Leg.qAt.active", "Rec.Leg.qAt.side"),
        ("p7 == 0", "p7 == 1"),
        ("CloseEmptied.taker", "CloseEmptied.pfl"),
        ("⟨27, slot", "⟨19, slot"),
    ):
        mutated = args["handler"].replace(old, new)
        assert mutated != args["handler"], old
        refuse(handler=mutated)


def main(baseline, candidate, compiler, out):
    sys.path.insert(0, str(compiler.resolve()))
    from rb import ir
    # Exercise both the public option and the Python API default. No
    # unrequested change to an existing profile or source is permitted.
    subprocess.run([sys.executable, "-I", str(PORT/"lean_core/project_candidate.py"),
                    str(baseline), str(candidate), str(out/"profiles"), "--include-bounty"], check=True)
    manifest = out/"profiles/project.json"
    dest = out/"generated"
    subprocess.run([sys.executable, "-I", str(PORT/"tools/port_cli.py"), "project",
                    str(manifest), str(candidate), "-o", str(dest)], check=True)
    report = json.loads((dest/"inventory.json").read_text())
    assert report["complete"] is True and report["missing"] == [] and len(report["selectors"]) == 24
    assert all(row["generated"] is True for row in report["selectors"].values())
    default = derive(baseline, candidate, out/"default")
    before, sources = collect(default, candidate)
    assert before["missing"] == [27] and before["complete"] is False
    for tag, row in before["selectors"].items():
        if tag != 27:
            assert row == report["selectors"][str(tag)], tag
            assert sources[row["output"]] == (dest/row["output"]).read_text(), tag
    row = report["selectors"]["27"]
    assert row["entry"] == "ClosePortfolio.closeEmptiedEntry" and row["operation"] == "IxOp.closeEmptied"
    assert row["linked_only"] is True and row["output"] == "close_emptied.root"
    source = (dest/row["output"]).read_text()
    assert source == EXPECTED and digest(source) == row["source_sha256"], source
    config = json.loads(manifest.read_text())
    module, = [m for m in config["modules"] if m["output"] == row["output"]]
    profile = json.loads((manifest.parent/module["profile"]).read_text())
    args = dict(handler=(candidate/module["handler"]).read_text(),
                record_source=(candidate/config["records"]).read_text(),
                constants=(candidate/config["constants"]).read_text(),
                dispatcher=(candidate/config["dispatcher"]).read_text(),
                profile=profile, linked_selector=27)
    assert lower(**args) == source
    # A repeated account fails while decoding the entry. Keep its error
    # distinct from errAlias inside the handler.
    assert profile["errors"]["entry"] == 1 and profile["errors"]["alias"] == 109
    from generated_policy import plan
    generated = {path.name:path.read_text() for path in dest.glob("*.root")}
    _, options = plan(report,generated)
    pair = "alias.beneficiary.portfolio"
    override = options["handler_errors"].get(source,{})
    assert override.get(pair,options["errors"][pair]) == profile["errors"]["entry"]
    mutations(args)
    check_flag()
    blob = ir.encode_typed(source, compact_predicates=True, signed_word=True)[0]
    assert blob
    result = dict(reference=CANDIDATE, generated=24, unchanged=23, selector=27,
                  source_sha256=digest(source), ir_sha256=sha256(blob).hexdigest(),
                  u32_flag_equivalence=True, linked=False, formal_equivalence=False)
    (out/"bounty.json").write_text(json.dumps(result,indent=2)+"\n")
    print(result)


if __name__ == "__main__":
    main(*map(Path,sys.argv[1:]))
