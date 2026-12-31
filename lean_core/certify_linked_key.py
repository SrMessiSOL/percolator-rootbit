"""Check the generated SetMatcher handler on exact linked Core ELF.

A finite set of independent fixed account length scopes, not a claim for
arbitrary loader lengths. The ABI witness and promise are independently
checked against Core's stored key layout and documented semantics.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

PIN="449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"
FIELD_SHA="b0a2a978613db30b797d1fd90cf6cb1a4da6151d292ea614309def9cf2752af2"
SIZES=((0,0),(3,19),(128,1))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("compiler",type=Path)
    p.add_argument("generated",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--project",type=Path,help="complete build_port.py output from the unified compiler")
    a=p.parse_args()
    compiler=a.compiler.resolve()
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from linked_project import check_revision,load_project,write_scopes,provenance,portfolio_witness
    revision=check_revision(compiler,a.project,PIN)
    if a.project is not None:
        assert a.generated.resolve(strict=True)==(a.project/"set_matcher.root").resolve(strict=True)
    os.environ["ROOTBIT_HOME"]=str(compiler)
    here=Path(__file__).resolve().parent
    sys.path[:0]=[str(compiler),str(here)]
    import integrated as core
    from rb import ir
    from rb.language import Program
    from rb.checks.promises import certify,certify_linked
    source=a.generated.read_bytes()
    contract=json.loads((here/"port-promises.json").read_text())["22"]
    witness=(here/contract["file"]).read_bytes().decode("utf8")
    assert source==portfolio_witness(witness,a.project).encode("utf8")
    assert contract["allow"]==["tag == 22","portfolio.lamports != 0","portfolio.magic == 1330398800","portfolio.trader == authority.key"]
    assert contract["set"]=={"portfolio.matcher":"context.key"} and contract["frame"]==[["portfolio","matcher",72,32]]
    assert contract["event"]==["22","clock","0","0","0"]
    model=Program(ir.encode_typed(source.decode("utf8"))[0])
    assert model.inputs=={"tag":(0,"u8")} and list(model.accounts)==["portfolio","authority","context"]
    record=model.accounts["portfolio"]
    assert record.size==904 and record.flags=={"mut","owned"}
    assert model.accounts["authority"].size is None and model.accounts["authority"].flags=={"signer"}
    assert model.accounts["context"].size is None and not model.accounts["context"].flags
    fields=sorted((o,k,n) for n,(o,k) in record.fields.items())
    assert [x for x in fields if x[0]>=96]==[(96,"pubkey","exchange"),(128,"pubkey","trader"),
                                            (160,"pubkey","matcher"),(192,"opaque800","state")],fields
    header=[x for x in fields if x[0]<96]
    magic=[x for x in header if x[0]<92]
    reserved=[x for x in header if x[0]>=92]
    for group,start in ((magic,88),(reserved,92)):
        assert [(o,k) for o,k,_ in group] in ([(start,"u32")],[(start+i,"u8") for i in range(4)])
    if len(magic)==1:
        guards=[f"allow portfolio.{magic[0][2]} == 1330398800"]
    else:
        guards=[f"allow portfolio.{n} == {b}" for (_,_,n),b in zip(magic,(1330398800).to_bytes(4,"little"),strict=True)]
    keep=["portfolio."+n for _,k,n in fields if n!="matcher" and not k.startswith("opaque")]
    if a.project is not None:
        image,digest=load_project(core,compiler,a.project,22,source.decode("utf8"))
    else:
        digest=FIELD_SHA
        routes,options=core.plan()
        assert {t for t,_ in routes}==core.SELECTORS and [s for t,s in routes if t==22]==[source.decode("utf8")]
        options["field_ranges"]=True
        image=core.check.bundle(routes,**options)
        assert sha256(image).hexdigest()==FIELD_SHA
        checked=core.check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
        assert checked["elf_sha256"]==FIELD_SHA
        core.inventory(checked["handlers"])
    a.output.mkdir(parents=True,exist_ok=False)
    (a.output/"set-matcher.root").write_bytes(source)
    elf=a.output/"full-core.elf";elf.write_bytes(image)
    results=[]
    for authority,context in SIZES:
        rule=["source set-matcher.root","input tag:u8",
              "account portfolio mut owned "+" ".join(f"{n}:{k}" for _,k,n in fields),
              f"account authority signer size={authority}",f"account context size={context}",
              "clock success","allow tag == 22","allow portfolio.lamports != 0",*guards,
              "allow portfolio.trader == authority.key","set portfolio.matcher = context.key",
              "keep "+" ".join(keep),"event 22; clock; 0; 0; 0",""]
        promise=a.output/f"matcher-{authority}-{context}.promise"
        promise.write_text("\n".join(rule))
        result={"metadata_sizes":[authority,context]}
        for label,proof in (("linked",lambda:certify_linked(promise,elf,selector=22)),
                            ("standalone",lambda:certify(promise))):
            try:
                _, report=proof()
            except (ValueError,TypeError,IndexError,KeyError) as e:
                report={"status":"inconclusive","reason":str(e)}
            result[label]=report
        results.append(result)
        print(json.dumps(result),flush=True)
    (a.output/"selector22.json").write_text(json.dumps({"selector":22,**provenance(a.project,revision),
          "full_elf_sha256":digest,"scopes":results,"all_loader_lengths_certified":False},indent=2)+"\n")
    assert all(r[k]["status"]=="proved" and r[k]["claims"]==dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved")
               for r in results for k in ("linked","standalone")),results
    if a.project is not None:
        write_scopes(a.output,22,digest,[r["linked"] for r in results])


if __name__=="__main__": main()
