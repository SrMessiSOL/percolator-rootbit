"""Independent NewPortfolio fixed-extent promise over the exact Core ELF.

Pinned Lean NewPortfolio.emptyPortfolio initializes the header and clears
every position. The Rootbit prefix ends after the owner key; the entire
remaining 832 bytes includes the rest of the default header and places.
No variable extent, history, CPI or transaction rollback theorem.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

PIN="28db0ad7e42b22e3c2ea888ab9921789070fb687"
FIELD_SHA="e813edca29272d99c02fe42fba936bb981dbe5f04ffe51908a4f18b64fd401d8"
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("compiler",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    compiler=a.compiler.resolve()
    assert subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()==PIN
    os.environ["ROOTBIT_HOME"]=str(compiler)
    here=Path(__file__).resolve().parent
    sys.path[:0]=[str(compiler),str(here)]
    import integrated as core
    from rb import ir
    from rb.language import Program
    from rb.checks.promises import certify,certify_linked
    source=(here/"new_portfolio.root").read_text()
    model=Program(ir.encode_typed(source)[0])
    assert model.inputs=={"tag":(0,"u8")} and list(model.accounts)==["dex","portfolio","owner"]
    dex,portfolio,owner=model.accounts.values()
    assert dex.size==80 and dex.fields=={"magic":(88,"u32"),"body":(92,"opaque76")}
    assert portfolio.minimum==72 and portfolio.size is None and portfolio.flags=={"signer","mut","owned","prefix"}
    assert portfolio.fields=={"magic":(88,"u32"),"reserved":(92,"u32"),"exchange":(96,"pubkey"),"trader":(128,"pubkey")}
    assert owner.size is None and not owner.fields and owner.flags=={"signer"}
    routes,options=core.plan()
    assert {t for t,_ in routes}==core.SELECTORS and [s for t,s in routes if t==5]==[source]
    options["field_ranges"]=True
    image=core.check.bundle(routes,**options)
    assert sha256(image).hexdigest()==FIELD_SHA
    checked=core.check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
    assert checked["elf_sha256"]==FIELD_SHA
    a.output.mkdir(parents=True,exist_ok=False)
    (a.output/"new_portfolio.root").write_text(source)
    elf=a.output/"full-core.elf";elf.write_bytes(image)
    results=[]
    for size in (0,3,128):
        rule="\n".join(["source new_portfolio.root","input tag:u8",
            "account dex owned magic:u32 body:opaque76",
            "account portfolio signer mut owned prefix magic:u32 reserved:u32 exchange:pubkey trader:pubkey tail=832",
            f"account owner signer size={size}",
            "clock success","allow tag == 5","allow dex.lamports != 0",
            "allow dex.magic == 1480934480","allow portfolio.lamports != 0",
            "allow portfolio.magic == 0",
            "keep dex.magic","set portfolio.magic = 1330398800","set portfolio.reserved = 0",
            "set portfolio.exchange = dex.key","set portfolio.trader = owner.key",
            "clear_tail portfolio","event 5; clock; 0; 0; 0",""])
        contract=a.output/f"portfolio-{size}.promise";contract.write_text(rule)
        result={"owner_size":size}
        for label,proof in (("linked",lambda:certify_linked(contract,elf,selector=5)),
                            ("standalone",lambda:certify(contract))):
            try:_,report=proof()
            except (ValueError,TypeError,KeyError,IndexError) as exc:report={"status":"inconclusive","reason":str(exc)}
            result[label]=report
        results.append(result)
        print(json.dumps(result),flush=True)
    (a.output/"selector5.json").write_text(json.dumps({"selector":5,"compiler":PIN,"core_elf_sha256":FIELD_SHA,
          "rootbit_source_automatically_generated":False,"scopes":results},indent=2)+"\n")
    assert all(r[label]["status"]=="proved" and r[label]["claims"]==dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved")
               for r in results for label in ("linked","standalone")),results
if __name__=="__main__":main()
