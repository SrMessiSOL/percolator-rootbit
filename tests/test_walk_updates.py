"""Generate the revised walk pair and check the second pass on concrete positions."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path[:0] = [str(HERE),str(PORT/"tools")]
from port_cli import clean
from port_scalar_records import Records
from port_walk_emit import generate
from test_offer_scalar import execute


def examples(inputs):
    src,cs,settle,portfolio = [clean(inputs[i]) for i in (0,4,5,6)]
    emit=Records([src,portfolio,settle],cs,34)
    # The view binds this packed word to its byte-wide stored status.
    class Header:
        packed={0:"m_word0"}
        def read(self,index,kind):
            assert (index,kind)==(4,"u8")
            return "m_status"
    emit.walk_layout=Header()
    zeros={}
    def bind(ty,path):
        if ty in ("UInt8","UInt64","Bool"):
            zeros[path]=0
            return path
        return {k:bind(t,path+"_"+k) for k,t in emit.types[ty].items()}
    args=[bind(t,k) for k,t in emit.defs["payOrClose"][0]]
    result=emit.call("payOrClose",args)
    byte,original,index,result["status"]=result.pop("word0")
    assert (byte,original,index)==("setByte","m_word0","4")
    size=10_000_000
    zeros.update(m_p_terms_mark=90_400_000,m_p_terms_active=1,m_p_terms_imBps=1000,m_p_terms_mmBps=500,
                 m_p_trader_units=size,m_p_side_units=2*size,m_p_side_contracts=2*size,
                 m_p_rest_units=2*size,m_p_rest_contracts=2*size,m_p_rest_openPositions=3,
                 m_rate=50,l_side=1,l_units=size)
    def run(cash,**changes):
        assert changes.keys()<=zeros.keys(),changes.keys()-zeros.keys()
        return execute((emit.lines,result),dict(zeros,m_p_trader_cash=cash,l_lock=cash,**changes))
    closed=run(4_000_000,s_c=2)
    assert (closed["gone"],closed["buffer"],closed["openPositions"],closed["spare"])==(1,4_000_000,2,3),closed
    assert closed["ownContracts"]==closed["otherContracts"]==size
    assert run(4_520_000)["gone"]==0
    assert run(4_000_000,s_d=1)["gone"]==0
    assert run(0,m_p_rest_buffer=1)["gone"]==1
    kept=run(0)
    assert kept["gone"]==kept["spare"]==kept["status"]==0 and kept["openPositions"]==3
    assert run(4_000_000,m_p_rest_buffer=2**64-1)==("error",34)


def main(candidate,compiler,out):
    sys.path.insert(0,str(compiler.resolve()))
    from rb import ir
    core=candidate/"Percolator/Core"
    inputs=[p.read_text() for p in (core/"Impl/PortfolioWalk.lean",core/"Compiled/Portfolio.lean",
            core/"Program.lean",core.parent/"Records.lean",core.parent/"Layout.lean",
            core/"Impl/Settle.lean",core/"Impl/Portfolio.lean")]
    base=PORT/"lean_core"
    config=json.loads((base/"port-walk-profile.json").read_text())
    names=config["layout"]["Portfolio"]["fields"]
    assert names.pop("reserved")=="pad"
    names["bankrupt"]="bankrupt"
    project=json.loads((base/"port-project.json").read_text())
    project.update(json.loads((base/"port-walk.json").read_text()))
    out.mkdir(parents=True,exist_ok=True)
    manifest=out/"project.json"
    manifest.write_text(json.dumps(project,indent=2)+"\n")
    (out/"port-walk-profile.json").write_text(json.dumps(config,indent=2)+"\n")
    dest=out/"generated"
    subprocess.run([sys.executable,"-I",str(PORT/"tools"/"port_cli.py"),"project",str(manifest),
                    str(candidate),"--inventory","-o",str(dest)],check=True)
    report=json.loads((dest/"inventory.json").read_text())
    assert len(report["selectors"])==24 and not report["complete"]
    assert {k for k,v in report["selectors"].items() if v["generated"]}=={"10","12"}
    for tag in (10,12):
        row=report["selectors"][str(tag)]
        source=(dest/row["output"]).read_text()
        assert ir.encode_typed(source)[0]
        assert source.count("in 0..len(books)")==2
        if tag==10:
            assert "portfolio.capital = spare" in source and "portfolio.bankrupt =" not in source
        else:
            assert "require free <= debt else 116" in source
            assert "if spare != 0\n    portfolio.bankrupt = 1\nend\nportfolio.capital = 0" in source
            assert "market.liquidation" in source and "market.move_limit" in source
        print("Generated",tag,row["source_sha256"],flush=True)
    examples(inputs)
    for i,old,new in [
        (0,"condWrites (s.c != 0)","condWrites (s.c == 0)"),
        (0,"(.put 0 Rec.Portfolio.bankruptWord","(.put 8 Rec.Portfolio.bankruptWord"),
        (0,"rate := least","rate := unknown"),
        (3,"((1 : UInt64) <<< 32)","((1 : UInt64) <<< 31)"),
    ]:
        changed=inputs.copy()
        changed[i]=changed[i].replace(old,new)
        assert changed!=inputs,old
        try:
            generate(*changed,config,"closeBroken")
        except ValueError:
            continue
        raise AssertionError(("unsupported walk accepted",old))


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
