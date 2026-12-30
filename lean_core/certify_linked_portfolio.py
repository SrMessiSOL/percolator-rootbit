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

PIN="0fe2c50289455996b50092bc4ba7091d849761de"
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
    assert dex.size==80 and dex.flags=={"owned"},dex
    assert portfolio.minimum==72 and portfolio.size is None and portfolio.flags=={"signer","mut","owned","prefix"},portfolio
    assert owner.size is None and not owner.fields and owner.flags=={"signer"},owner
    def physical(account):
        return sorted((o,k,n) for n,(o,k) in account.fields.items())
    dfields,pfields=physical(dex),physical(portfolio)
    print("Actual fixed prefix ABI",dfields,pfields,flush=True)
    assert [x[:2] for x in dfields if x[0]>=92]==[(92,"opaque76")],dfields
    assert [x[:2] for x in pfields if x[0]>=96]==[(96,"pubkey"),(128,"pubkey")],pfields
    def word_lanes(fields,offset,constant):
        segment=[x for x in fields if offset<=x[0]<offset+4]
        if [x[:2] for x in segment]==[(offset,"u32")]:
            return [(segment[0][2],constant)]
        assert [x[:2] for x in segment]==[(offset+i,"u8") for i in range(4)],segment
        return [(n,b) for (_,_,n),b in zip(segment,constant.to_bytes(4,"little"),strict=True)]
    dmagic=word_lanes(dfields,88,1480934480)
    pmagic=word_lanes(pfields,88,1330398800)
    reserved=word_lanes(pfields,92,0)
    exchange,trader=[x[2] for x in pfields if x[0]>=96]
    def layout(fields):return " ".join(f"{n}:{k}" for _,k,n in fields)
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
            "account dex owned "+layout(dfields),
            "account portfolio signer mut owned prefix "+layout(pfields)+" tail=832",
            f"account owner signer size={size}",
            "clock success","allow tag == 5","allow dex.lamports != 0",
            *[f"allow dex.{n} == {v}" for n,v in dmagic],"allow portfolio.lamports != 0",
            *[f"allow portfolio.{n} == 0" for n,_ in pmagic],
            "keep "+" ".join("dex."+n for n,_ in dmagic),
            *[f"set portfolio.{n} = {v}" for n,v in (*pmagic,*reserved)],
            f"set portfolio.{exchange} = dex.key",f"set portfolio.{trader} = owner.key",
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
