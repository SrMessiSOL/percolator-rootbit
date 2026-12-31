"""Regenerate a constructor, check the independent model and the dispatch bindings."""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"tools"), str(ROOT/"lean_core")]
from port_cli import lower
from source_market import verify, witness


def main(ref):
    source = (ref/"Percolator/Core/Impl/CreateMarket.lean").read_text()
    records = (ref/"Percolator/Records.lean").read_text()
    constants = (ref/"Percolator/Layout.lean").read_text()
    dispatcher = (ref/"Percolator/Core/Program.lean").read_text()
    cfg = json.loads((ROOT/"lean_core/port-constructor-profile.json").read_text())
    def emit(handler=source, definitions=constants, profile=cfg):
        return lower(handler, records, definitions, profile, dispatcher=dispatcher)
    actual = emit()
    expected = (ROOT/"lean_core/create_market.root").read_text()
    require_lines = [l for l in expected.splitlines() if not l.startswith("#")]
    if actual.splitlines() != require_lines:
        from difflib import unified_diff
        raise AssertionError("\n".join(unified_diff(require_lines, actual.splitlines())))
    verify(actual)
    witness(actual, "generated constructor")
    for old, new in [
        ("← arg 209","← arg 208"), ("Scalar.add s.number 1","Scalar.sub s.number 1"),
        ("signer    := true","signer    := false"), ("(market, dex)]","(market, oracle)]"),
        ("!(k == Pubkey.zero)","(k == Pubkey.zero)"), ("Rec.Market.init (marketOf s now)","Rec.Market.init (marketOf s 0)"),
        ("windDownSlot := 0,", ""), ("IxOp.createMarket.toUInt64","IxOp.claimReward.toUInt64"),
    ]:
        changed = source.replace(old,new)
        assert changed != source, old
        try:
            emit(changed)
        except ValueError:
            continue
        raise AssertionError(old)
    # Vary the program, names, price-step coefficient, cap, starting values,
    # counter and opcode. Their changes must propagate from the Lean input.
    alt = source.replace("5 * step", "6 * step").replace("<= 1500","<= 1400")
    alt = alt.replace("Scalar.add s.number 1", "Scalar.add s.number 3")
    alt = alt.replace("minBufferBps", "requiredBps")
    args = {**cfg, "program":"register_record", "fields":dict(cfg["fields"])}
    args["fields"].pop("minBufferBps")
    args["fields"]["requiredBps"] = "retained"
    result = lower(alt.replace("windDownSlot := 0", "windDownSlot := now"),
                   records.replace("minBufferBps", "requiredBps"),
                   re.sub(r"(def createMarket\s*: UInt8 := )2\b", r"\g<1>51", constants), args,
                   dispatcher=dispatcher)
    for term in ("program register_record", "tag == 51", "6 * move", "move <= 1400",
                 "number + 3", "market.retained = retained", "market.wind_down_slot = now"):
        assert term in result, term
    print("Constructor regenerated with source obligations, eight negative controls and varied input")

if __name__=="__main__":
    main(Path(sys.argv[1]))
