"""Use actual imported CPI schemas with independent resolved bindings."""

import json
import sys
from pathlib import Path
import subprocess
from copy import deepcopy

def main():
    folder=Path(sys.argv[1])
    compiler=Path(sys.argv[2]).resolve()
    commit=subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()
    assert commit=="bd98a75ae0b75ef76ed8fdad876588b56b3e123e"
    port=Path(__file__).resolve().parents[1]
    sys.path[:0]=[str(port/"tools"),str(compiler)]
    from kernel_cpi import CpiContracts,emit_transaction_invoke,TOKEN
    from rb import ir
    from rb.compiler import compile_program
    from rb.semantics import analyze
    from hashlib import sha256
    graph=json.loads((folder/"core-kernel.json").read_text())
    entries=json.loads((folder/"effect-plan.json").read_text())["entries"]
    calls=[c for e in entries for c in e["cpi_contracts"]]
    assert len(calls)==8 and all(not c["machine_certified"] for c in calls)
    assert sum(bool(c["signer_seeds"]) for c in calls)==4
    bytag={e["selector"]:e for e in entries}
    for tag in (6,7,8,9,21,24,25):
        c,=bytag[tag]["cpi_contracts"]
        assert [(m["writable"],m["signer"]) for m in c["metas"]]==[
            (True,"none"),(False,"none"),(True,"none"),(False,"pda" if c["signer_seeds"] else "transaction")]
        assert [p["kind"] for p in c["payload"]]==["u8","u64","u8"] and c["payload"][0]["literal"]==12
    # Independent binding fixtures: actual importer descriptions, not
    # Percolator's concrete account/data binding. Validate with unified compiler.
    def fixture(contract,values,prefix,expected):
        def bind(ref,kind):
            return next((v for r,k,v in values if r==ref and k==kind),None)
        stmt=emit_transaction_invoke(contract,bind)
        assert stmt==expected,stmt
        source=prefix+stmt+"\naccept\n"
        result=analyze(source)
        assert len(result.invocations)==1
        image=compile_program(ir.encode(source))[0]
        assert len(image)>120
        print("Resolved CPI fixture",sha256(image).hexdigest(),stmt)
    c,=bytag[6]["cpi_contracts"]
    prefix=f"""program voucher
checked integers
input amount:u64 precision:u8
account debit mut
account mint
account credit mut
account operator signer
callee spl "{TOKEN}"
"""
    values=[(c["program"],"account","spl")]+[(m["account"],"account",name) for m,name in zip(c["metas"],("debit","mint","credit","operator"),strict=True)]
    values += [(c["payload"][1]["ref"],"u64","amount"),(c["payload"][2]["ref"],"u8","precision")]
    fixture(c,values,prefix,"invoke(spl, [write(debit), read(mint), write(credit), sign(operator)], [u8(12), u64(amount), u8(precision)])")
    c,=bytag[0]["cpi_contracts"]
    prefix=f"""program register_token
checked integers
input tag:u8
account destination mut
account mint
account beneficiary
callee spl "{TOKEN}"
"""
    values=[(c["program"],"account","spl"),(c["metas"][0]["account"],"account","destination"),
            (c["metas"][1]["account"],"account","mint"),(c["payload"][1]["ref"],"pubkey_ptr","beneficiary.key")]
    fixture(c,values,prefix,"invoke(spl, [write(destination), read(mint)], [u8(18), pubkey(beneficiary.key)])")
    try:
        emit_transaction_invoke(bytag[7]["cpi_contracts"][0],lambda *_:None)
    except ValueError as exc: assert "PDA seed lowering" in str(exc)
    else: raise AssertionError("PDA terms must not fall back")
    # Remove the preceding check from a real normalized call sequence.
    def strip(steps):
        result=[]
        for row in steps:
            if row["kind"]=="cpi-check": continue
            if row["kind"]=="branch":
                for arm in ("then","otherwise"):row[arm]["steps"]=strip(row[arm]["steps"])
            result.append(row)
        return result
    try: CpiContracts(graph).collect(strip(deepcopy(bytag[6]["steps"])))
    except ValueError as exc: assert "earlier check" in str(exc)
    else: raise AssertionError("missing check accepted")
    print("Eight actual CPI descriptors, two independent resolved invoke builds; missing check and unresolved PDA rejected.")
    print("No Core CPI machine semantics certified.")
if __name__=="__main__":main()
