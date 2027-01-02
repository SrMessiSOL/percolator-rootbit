"""Independent Resolve/HandOn arithmetic promise over the full Core ELF.

Reference: pinned Percolator Lean Resolve.lean and HandOn.lean, with
physical offsets from Records.lean. This is not an automated source port.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

PIN="449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"
FIELD_SHA="b0a2a978613db30b797d1fd90cf6cb1a4da6151d292ea614309def9cf2752af2"
MAX=2**64-1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("compiler",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--project",type=Path,help="complete build_port.py output from the unified compiler")
    a=p.parse_args()
    compiler=a.compiler.resolve()
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from linked_project import check_revision,load_project,write_scopes,provenance
    revision=check_revision(compiler,a.project,PIN)
    os.environ["ROOTBIT_HOME"]=str(compiler)
    here=Path(__file__).resolve().parent
    sys.path[:0]=[str(compiler),str(here)]
    import integrated as core
    from rb import ir
    from rb.language import Program
    from rb.checks.promises import certify,certify_linked
    source=(here/"resolve_market.root").read_text()
    model=Program(ir.encode_typed(source)[0])
    assert model.inputs=={"tag":(0,"u8")} and list(model.accounts)==["market"]
    rec=model.accounts["market"]
    assert rec.flags=={"mut","owned"} and rec.size==472
    fields=sorted((o,k,n) for n,(o,k) in rec.fields.items())
    expected=[(92,"u8","status"),(93,"opaque75","info"),(168,"opaque32","reward_key"),
              (200,"opaque32","insurance_key"),(232,"opaque32","buffer_key"),(264,"opaque144","terms")]
    expected += [(408+8*i,"u64",n) for i,n in enumerate(("long_oi","short_oi","long_raw","short_raw","legs","pool",
                  "insurance","gains","fronted","buffer","rewards","numerator","denominator"))]
    expected += [(512,"opaque32","tail"),(544,"u64","wind_down_slot"),(552,"opaque8","reserve")]
    assert [x for x in fields if x[0]>=92]==expected,fields
    magic=[x for x in fields if x[0]<92]
    if len(magic)==1:
        assert magic[0][:2]==(88,"u32")
        guards=[f"allow market.{magic[0][2]} == 1347701581"]
    else:
        assert [(o,k) for o,k,_ in magic]==[(88+i,"u8") for i in range(4)]
        guards=[f"allow market.{n} == {b}" for (_,_,n),b in zip(magic,(1347701581).to_bytes(4,"little"),strict=True)]
    views={"reward_key","insurance_key","buffer_key"}
    # The upstream functional specification defines three amounts that
    # move when gains reach zero: pool, loose buffer and orphan insurance.
    # On nonnegative values, every checked intermediate add is bounded by
    # its final sum; hence these widened inequalities are the exact domain.
    done="market.gains == 0"
    has_ins="market.insurance_key != 0"
    no_buf="market.buffer_key == 0"
    no_rec="market.reward_key == 0"
    pool=f"(market.pool if {done} else 0)"
    loose=f"(market.buffer if {done} and {no_buf} else 0)"
    orphan=f"(market.insurance if {done} and market.insurance_key == 0 else 0)"
    to_ins=f"({pool} if {has_ins} else 0) + ({loose} if {has_ins} and {no_rec} else 0)"
    new_ins=f"market.insurance - {orphan} + {to_ins}"
    # Cases avoid negation outside the existing independent expression grammar.
    new_rewards=f"market.rewards + ({pool} if market.insurance_key == 0 else 0) + ({loose} if market.insurance_key == 0 or market.reward_key != 0 else 0) + {orphan}"
    updates={"status":"2","fronted":"0","numerator":"market.pool if market.pool < market.gains else market.gains",
             "denominator":"market.gains","pool":f"market.pool - {pool}","buffer":f"market.buffer - {loose}",
             "insurance":new_ins,"rewards":new_rewards}
    keep=["market."+n for _,k,n in fields if n not in updates and (not k.startswith("opaque") or n in views)]
    rules=["source resolve_market.root","input tag:u8",
           "account market mut owned "+" ".join(f"{n}:{'pubkey' if n in views else k}" for _,k,n in fields),
           "clock success","allow tag == 16","allow market.lamports != 0",*guards,"allow market.status == 1",
           "allow clock > market.wind_down_slot",
           *[f"allow market.{n} == 0" for n in ("long_oi","short_oi","long_raw","short_raw","legs")],
           f"allow {new_ins} <= {MAX}",f"allow {new_rewards} <= {MAX}",
           *[f"set market.{n} = {v}" for n,v in updates.items()],
           "keep "+" ".join(keep),"event 16; clock; market.gains; 0; 0",""]
    if a.project is not None:
        image,digest=load_project(core,compiler,a.project,16,source)
    else:
        digest=FIELD_SHA
        routes,options=core.plan()
        assert {t for t,_ in routes}==core.SELECTORS and [s for t,s in routes if t==16]==[source]
        options["field_ranges"]=True
        image=core.check.bundle(routes,**options)
        assert sha256(image).hexdigest()==FIELD_SHA
        checked=core.check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
        assert checked["elf_sha256"]==FIELD_SHA
    a.output.mkdir(parents=True,exist_ok=False)
    (a.output/"resolve_market.root").write_text(source)
    promise=a.output/"resolve_market.promise";promise.write_text("\n".join(rules))
    elf=a.output/"full-core.elf";elf.write_bytes(image)
    results={}
    for label,proof in (("linked",lambda:certify_linked(promise,elf,selector=16)),
                        ("standalone",lambda:certify(promise))):
        try: _,report=proof()
        except (ValueError,TypeError,KeyError,IndexError) as exc: report={"status":"inconclusive","reason":str(exc)}
        results[label]=report
        print(label,json.dumps(report),flush=True)
    (a.output/"selector16.json").write_text(json.dumps({"selector":16,**provenance(a.project,revision),"core_elf_sha256":digest,
          "rootbit_source_automatically_generated":a.project is not None,"results":results},indent=2)+"\n")
    assert all(r["status"]=="proved" and r["claims"]==dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved") for r in results.values()),results
    from resolution_invariant import conservation
    invariant=conservation(promise,results["linked"],results["standalone"])
    (a.output/"resolve-conservation.json").write_text(json.dumps(invariant,indent=2)+"\n")
    print("Resolve monetary invariant",json.dumps(invariant),flush=True)
    if a.project is not None:
        write_scopes(a.output,16,digest,[results["linked"]])


if __name__=="__main__":main()
