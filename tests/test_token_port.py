"""Generate the creation handler and challenge role, seed and wrapper provenance."""
import json
from pathlib import Path
import re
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
    raise AssertionError("unsupported token initializer accepted")


def main(reference,compiler):
    sys.path.insert(0,str(compiler.resolve()))
    from rb import ir
    lean=reference/"Percolator"
    source=lean/"Core/Impl/InitDex.lean"
    dispatcher=lean/"Core/Program.lean"
    records=lean/"Records.lean"
    layout=lean/"Layout.lean"
    profile=PORT/"lean_core/port-create-token.json"
    with TemporaryDirectory() as out:
        generated=Path(out)/"generated.root"
        subprocess.run([sys.executable,"-I",str(PORT/"tools/port_cli.py"),str(source),
                        "--dispatcher",str(dispatcher),"--records",str(records),"--constants",str(layout),
                        "--profile",str(profile),"-o",str(generated)],check=True)
        result=generated.read_text()
        target=(PORT/"lean_core/init_dex.root").read_text()
        assert result==target,result
        assert ir.encode_typed(result)[0]==ir.encode_typed(target)[0]
    raw=source.read_text();cs=layout.read_text();ds=dispatcher.read_text()
    rs=records.read_text();cfg=json.loads(profile.read_text())
    def emit(handler=raw,values=cs,program=ds,config=cfg):
        return lower(handler,rs,values,config,dispatcher=program)
    for first,second in (("authority := InitDexAcc.vault","authority := InitDexAcc.payer"),
                         ("seed1 := .account InitDexAcc.dex","seed1 := .account InitDexAcc.payer"),
                         ("exactSize := some 82","exactSize := some 81"),("ready == 1","ready != 0"),
                         ("v.freezeTag == 0","v.freezeTag == 1"),("signer := true","signer := false"),
                         ("argByteAt 1","argByteAt 0"),("signer.bump v","0 v")):
        altered=raw.replace(first,second)
        assert altered!=raw
        refuses(lambda:emit(handler=altered))
    for first,second in (("(.token dexVault)","(.token otherVault)"),
                         ("InitDexAcc.count initDexBody","InitDexAcc.count wrongBody"),
                         ("IxOp.initDex, initDexEntry","IxOp.initDex, wrongEntry")):
        altered=ds.replace(first,second)
        assert altered!=ds
        refuses(lambda:emit(program=altered))
    # Alternate seed, record default, account name and selector are all
    # computed from their bindings. No fixed project or tag in the lowerer.
    altered=raw.replace("⟨0, slot","⟨43, slot").replace("nextMarketId := 1","nextMarketId := 9")
    values=re.sub(r"(def initDex\s*: UInt8 := )0\b",r"\g<1>43",cs).replace("0x746C7664","0x64636261")
    other=dict(cfg,program="create_receipt",roles=dict(cfg["roles"],vault="escrow"))
    generated=emit(handler=altered,values=values,config=other)
    assert 'pda escrow = ["abcd", dex.key]' in generated and "dex.serial = 9" in generated
    assert "require tag == 43" in generated and "log64(43, slot, 0, 0, 0)" in generated
    assert "create_pda(payer, escrow, system, classic, mint, escrow)" in generated
    print("Token creation source and typed IR matched. Changed seed, role, initialization and dispatch controls passed.")


if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
