"""Rebuild a checked indexed transfer and ensure unsupported mutations stay visible."""
from pathlib import Path
from difflib import unified_diff
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
from port_cli import lower


def main(ref):
    impl = ref/"Percolator/Core/Impl"
    handler = (impl/"Claim.lean").read_text()
    args = dict(record_source=(ref/"Percolator/Records.lean").read_text(),
                constants=(ref/"Percolator/Layout.lean").read_text(),
                dispatcher=(ref/"Percolator/Core/Program.lean").read_text(),
                support=(impl/"HandOn.lean").read_text(),
                profile=json.loads((ROOT/"lean_core/port-indexed.json").read_text()))
    expected = (ROOT/"lean_core/claim_resolved.root").read_text()
    actual = lower(handler, **args)
    assert actual == expected, "\n".join(unified_diff(expected.splitlines(),actual.splitlines()))
    for before,after in [("place.toUInt64 <","place.toUInt64 <="), ("0, Pubkey.zero","1, Pubkey.zero"),
                         ("else v.den","else v.num"),("v.pool - pay","v.pool + pay"),
                         ("v.base ⟨","v.gain ⟨"),("v.gain, 0, 0⟩","v.num, 0, 0⟩"),
                         (".totalPosPnl n.gains",".realizedPool n.gains")]:
        assert before in handler
        try:
            lower(handler.replace(before,after), **args)
        except ValueError:
            continue
        raise AssertionError("unsupported term accepted "+after)
    changed=lower(handler.replace("qAt.posPnl","qAt.rawBasis"),**args)
    assert "let gain:u64 = load64(portfolio, base + 48)" in changed and actual!=changed
    print("Generated indexed ratio transfer with exact record reset, 7 refusals, shifted read")


if __name__=="__main__":
    main(Path(sys.argv[1]))
