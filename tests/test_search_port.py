"""First-match close lowering, field correspondence and mutation controls."""
import json
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PORT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PORT/"tools"))
from port_cli import lower


def refuses(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("unverified close semantics accepted")


def main(reference,compiler):
    sys.path.insert(0,str(compiler.resolve()))
    from rb import ir
    lean=reference/"Percolator"
    source=lean/"Core/Impl/ClearPosition.lean"
    dispatcher=lean/"Core/Program.lean"
    records=lean/"Records.lean"
    layout=lean/"Layout.lean"
    profile=PORT/"lean_core/port-search.json"
    with TemporaryDirectory() as out:
        generated=Path(out)/"search.root"
        subprocess.run([sys.executable,"-I",str(PORT/"tools/port_cli.py"),str(source),
                        "--dispatcher",str(dispatcher),"--records",str(records),"--constants",str(layout),
                        "--profile",str(profile),"-o",str(generated)],check=True)
        result=generated.read_text()
        target=(PORT/"lean_core/clear_position.root").read_text()
        assert result==target,result
        assert ir.encode_typed(result)[0]==ir.encode_typed(target)[0]
    raw=source.read_text();cs=layout.read_text();rs=records.read_text()
    cfg=json.loads(profile.read_text())
    def emit(body=raw,values=cs,record=rs):
        return lower(body,record,values,cfg,dispatcher=dispatcher.read_text())
    for old,new in (("active != 0","active == 0"),("6, 7]","6, 6]"),("<<< 8","<<< 16"),
                    ("contracts held","contracts units"),("n.oiLong","n.oiShort"),
                    ("checkedSub s.totalMm","checkedAdd s.capital"),("s.units contracts units","s.units units contracts"),
                    ("s.gain == 0","s.gain > 0"),(".cachedIm 0",".cachedIm 1"),("then a else b","then b else a")):
        mutated=raw.replace(old,new)
        assert mutated!=raw,old
        refuses(lambda:emit(mutated))
    # Exercise a different array length. The search and the sentinel, size
    # check and reset count must stay tied to the declared physical layout.
    smaller=re.sub(r"(def MAX_LEGS\s*: UInt64 := )8\b",r"\g<1>3",cs)
    changed=emit(raw.replace("[0, 1, 2, 3, 4, 5, 6, 7]","[0, 1, 2]"),smaller)
    assert "for j in 0..3" in changed and "require offset < 288" in changed
    assert "require data_len(portfolio) == 424" in changed
    assert "for k in 0..12" in changed
    for old,new in (("Leg.size * j","Leg.size + j"),("Leg.size * MAX_LEGS","Leg.size * 16")):
        altered=rs.replace(old,new)
        assert altered!=rs
        refuses(lambda:emit(record=altered))
    print("Indexed close source and typed IR matched. Slot count, branch, reset mask and control mutations passed.")


if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
