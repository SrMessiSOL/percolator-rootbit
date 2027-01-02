"""Cross-check partition lowering against an independent distribution and the linked source."""
import json
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PORT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PORT/"tools"))
from port_cli import lower
from port_flow import transfer_matrix, schedule


def refuses(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("unsupported flow accepted")


def independent():
    sample="""
namespace Sample
structure Result where
  (unallocated member reserve : UInt64)
@[inline] def split (owed pending first second : UInt64) (toA : Bool) : Scalar Result := do
  let closes := owed == 0
  let gross := if closes then pending else 0
  let sent := if toA then gross else 0
  let a ← Scalar.add first sent
  let b ← Scalar.add second (gross - sent)
  return ⟨pending - gross, a, b⟩
end Sample
"""
    name,shape,outputs,table=transfer_matrix(sample)
    assert (name,shape,outputs)==("split","Result",["unallocated","member","reserve"])
    assert table=={(False,):{0:2,1:1,2:2},(True,):{0:1,1:1,2:2}}
    code=schedule(table,[(40,False)],["pending","left","right"],"state",73)
    assert "    if is_zero(state, 40, 32) == 1" in code
    assert "        left = left + state.pending" in code and "        right = right + state.pending" in code
    for old,new in (("first sent","first first"),("gross - sent","sent - gross"),
                    ("pending - gross","pending"),("Scalar.add","Scalar.sub"),
                    ("if closes then","if toA then"),("let a ←","let unused ← Scalar.add first second\n  let a ←")):
        mutated=sample.replace(old,new)
        assert sample!=mutated
        refuses(lambda:transfer_matrix(mutated))


def main(reference,compiler):
    independent()
    sys.path.insert(0,str(compiler.resolve()))
    from rb import ir
    lean=reference/"Percolator"
    source=lean/"Core/Impl/Resolve.lean"
    support=lean/"Core/Impl/HandOn.lean"
    dispatcher=lean/"Core/Program.lean"
    records=lean/"Records.lean"
    layout=lean/"Layout.lean"
    profile=PORT/"lean_core/port-flow.json"
    raw=source.read_text()
    helper=support.read_text()
    _,_,_,table=transfer_matrix(helper)
    for insured,free,rewarded in product([False,True],repeat=3):
        assert table[insured,free,rewarded]=={
            0:1 if insured else 3,
            1:1 if insured else 3,
            2:(1 if insured and not rewarded else 3) if free else 2,
            3:3}
    with TemporaryDirectory() as out:
        generated=Path(out)/"flow.root"
        subprocess.run([sys.executable,"-I",str(PORT/"tools/port_cli.py"),str(source),
                        "--dispatcher",str(dispatcher),"--support",str(support),
                        "--records",str(records),"--constants",str(layout),
                        "--profile",str(profile),"-o",str(generated)],check=True)
        result=generated.read_text()
        target=(PORT/"lean_core/resolve_market.root").read_text()
        assert result==target,result
        assert ir.encode_typed(result)[0]==ir.encode_typed(target)[0]
    def emit(body=raw,functions=helper):
        return lower(body,records.read_text(),layout.read_text(),json.loads(profile.read_text()),
                     dispatcher=dispatcher.read_text(),support=functions)
    for old,new in (("v.since < slot","v.since <= slot"),(">>> 48",">>> 40"),("v.pool < v.gains","v.gains < v.pool"),
                    ("h.insurance","h.rewards"),("v.maxFrontBps","v.reserved")):
        altered=raw.replace(old,new)
        assert altered!=raw
        refuses(lambda:emit(body=altered))
    for old,new in (("some_ orphan","some_ loose"),("insurance - orphan","insurance - loose"),
                    ("pool - fromPool","pool"),("Scalar.add","Scalar.sub")):
        altered=helper.replace(old,new)
        assert altered!=helper
        refuses(lambda:emit(functions=altered))
    renamed=helper.replace("handOn","allocate").replace("fromPool","fromPot")
    assert emit(raw.replace("handOn","allocate"),renamed)==target
    changed=emit(functions=helper.replace("&& !hasRecipient","&& hasRecipient"))
    assert "if is_zero(market, 80, 32) == 0" in changed and changed!=target
    print("Checked flow generation matched selector 16, typed IR and all helper partitions. No ELF proof credit.")


if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
