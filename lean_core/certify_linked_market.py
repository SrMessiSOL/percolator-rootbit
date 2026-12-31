"""CreateMarket contract from the independent market_model and fixed Lean ABI.

Certify the supplied full Core image and its standalone companion. The
integer margin relation is expressed without intermediate rounded
multiplication, and every word of the 128-byte initial record area is
included. Only fixed metadata lengths and a successful clock are modeled.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

PIN = "449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"
FIELD_SHA = "b0a2a978613db30b797d1fd90cf6cb1a4da6151d292ea614309def9cf2752af2"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("compiler", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--project",type=Path,help="Certify the exact complete Port CLI program.elf with the pinned verifier")
    a = p.parse_args()
    if not __debug__:
        p.error("certification requires enabled assertions")
    compiler = a.compiler.resolve()
    assert subprocess.check_output(["git", "-C", str(compiler), "rev-parse", "HEAD"], text=True).strip() == PIN
    os.environ["ROOTBIT_HOME"] = str(compiler)
    here = Path(__file__).resolve().parent
    sys.path[:0] = [str(compiler), str(here)]
    import rb
    import integrated as core
    from rb import ir
    from rb.language import Program
    from market_partition import certify_market
    assert compiler in Path(rb.__file__).resolve().parents
    source = ((a.project or here) / "create_market.root").read_text()
    model = Program(ir.encode_typed(source)[0])
    words = "im mm liq trade move oi age minimum funding front".split()
    keys = "reward insurer provider refund".split()
    assert model.input_size == 217
    assert model.inputs == {"tag": (0, "u8"), "min_buffer": (209, "u64"), **{n: (1+8*i, "u64") for i,n in enumerate(words)},
                            **{n: (81+32*i, "pubkey") for i,n in enumerate(keys)}}
    assert list(model.accounts) == ["dex", "market", "mint", "oracle"]
    dex, market, mint, oracle = model.accounts.values()
    assert dex.size == 80 and dex.flags == {"mut", "owned"}
    assert market.size == 472 and market.flags == {"signer", "mut", "owned"}
    assert all(x.size is None and not x.flags and not x.fields for x in (mint, oracle))

    # The model states offsets in account data, independent of typed IR names.
    def physical(account):
        return sorted((at-88, kind, name) for name,(at,kind) in account.fields.items())
    dfields, mfields = physical(dex), physical(market)
    print("CreateMarket physical layout", dfields, mfields, flush=True)
    def lane(fields, at, kind):
        hits = [(name,k) for offset,k,name in fields if offset == at]
        assert len(hits)==1 and hits[0][1]==kind, (fields,at,kind)
        return hits[0][0]
    def small(fields, at, size):
        rows = [(offset,k,n) for offset,k,n in fields if at <= offset < at+size]
        end = at
        result = []
        for offset,kind,name in rows:
            assert offset==end and kind in ("u8","u16","u32"), rows
            width=int(kind[1:])//8
            result.append((name,offset-at,width))
            end+=width
        assert end==at+size, rows
        return result
    def condition(role, layout, value):
        return [f"allow {role}.{name} == {int.from_bytes(value.to_bytes(sum(w for _,_,w in layout),'little')[off:off+w],'little')}"
                for name,off,w in layout]
    def assign(role, layout, value):
        if isinstance(value,int):
            lines=condition(role,layout,value)
            return [x.replace("allow ","set ",1).replace(" == "," = ",1) for x in lines]
        return [f"set {role}.{name} = ({value} // {256**off}) % {256**w}" for name,off,w in layout]
    dmagic=small(dfields,0,4)
    mmagic=small(mfields,0,4)
    dserial=lane(dfields,72,"u64")
    mserial=lane(mfields,8,"u64")
    dquote=lane(dfields,8,"pubkey")
    def layout(fields, region=None):
        return " ".join(f"{name}:{'words128' if name==region else kind}" for _,kind,name in fields)
    empty=lane(mfields,320,"opaque128")
    # Independently require all 472 bytes to be covered by the declared layout;
    # every named market field is assigned exactly once in the promise parser.
    settings = "im mm liq trade move oi minimum age funding".split()
    neutral=2**62
    outputs = [(16,"pubkey","dex.key"),(48,"pubkey","oracle.key"),
               (80,"pubkey","reward"),(112,"pubkey","insurer"),(144,"pubkey","provider"),(176,"pubkey","refund")]
    outputs += [(208+8*i,"u64",v) for i,v in enumerate(settings)]
    outputs += [(280,"u64","0"),(288,"u64","clock"),(296,"u64",str(neutral)),(304,"u64",str(neutral)),
                (312,"u64",str(neutral)),(448,"u64",str(neutral)),
                (456,"u64","0"),(464,"u64","min_buffer")]
    maxword=2**64-1
    step="(5 * move + (12 * move * move + 9999) // 10000)"
    # ceil((10000+liq)*step/10000)+liq <= mm exactly iff this relation holds.
    margin=f"({step} * (10000 + liq)) + liq * 10000 <= mm * 10000"
    # Oracle/quote roles are metadata-only, assumed fixed extents 0 and 82.
    admission = ["clock success","allow tag == 2","allow dex.lamports != 0",
                 *condition("dex",dmagic,1480934480),"allow market.lamports != 0",
                 *condition("market",mmagic,0),f"allow dex.{dquote} == mint.key",
                 f"allow dex.{dserial} > 0",f"allow dex.{dserial} < {maxword}",
                 "allow im <= 10000","allow mm <= im","allow liq <= mm",
                 "allow move >= 1","allow move <= 1500","allow "+margin,
                 "allow mm + move <= im","allow age >= 1","allow age <= 1512000",
                 "allow minimum > 0","allow minimum <= 100000000000000000","allow oi > 0",
                 "allow oi <= 10000000000000","allow trade <= 1000","allow front <= 10000","allow min_buffer <= 10000",
                 "allow funding == 0 or (((funding // 4294967296) % 65536 >= 1) and ((funding // 4294967296) % 65536 <= 1000))",
                 "allow reward != 0 or (trade == 0 and insurer != 0)","allow refund != 0"]
    # Check small fields by byte ranges, irrespective of narrow typed-IR lanes.
    effects = ["keep "+" ".join("dex."+n for _,_,n in dfields if n!=dserial),
               f"set dex.{dserial} = dex.{dserial} + 1",
               *assign("market",mmagic,1347701581),*assign("market",small(mfields,4,2),0),
               *assign("market",small(mfields,6,2),"front"),
               f"set market.{mserial} = dex.{dserial}",
               *[f"set market.{lane(mfields,at,k)} = {value}" for at,k,value in outputs],
               "clear_words market."+empty, f"event 2; clock; dex.{dserial}; 0; 0"]
    contract_text="\n".join(["source create_market.root",
              "input tag:u8 "+" ".join(n+":u64" for n in words)+" "+" ".join(n+":pubkey" for n in keys)+" min_buffer:u64",
              "account dex mut owned "+layout(dfields),
              "account market signer mut owned "+layout(mfields,empty),
              "account mint size=82","account oracle size=0",*admission,*effects,""])
    a.output.mkdir(parents=True,exist_ok=False)
    (a.output/"create_market.root").write_text(source)
    contract=a.output/"create-market.promise";contract.write_text(contract_text)
    if a.project is None:
        routes,options=core.plan()
        assert {tag for tag,_ in routes}==core.SELECTORS and [s for tag,s in routes if tag==2]==[source]
        options["field_ranges"]=True
        image=core.check.bundle(routes,**options)
        assert sha256(image).hexdigest()==FIELD_SHA
        proof=core.check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
        assert proof["elf_sha256"]==FIELD_SHA
        digest=FIELD_SHA
        build={"compiler":PIN,"verifier":PIN}
    else:
        # Never rebuild or slice a supplied image. Use the generated witness
        # only for its ABI and verify the complete program from PC zero.
        from linked_project import provenance,load_project,write_scopes
        image,digest=load_project(core,compiler,a.project,2,source)
        build=provenance(a.project,PIN)
        assert digest==sha256(image).hexdigest()
    elf=a.output/"full-core.elf";elf.write_bytes(image)
    results={}
    checks=[("linked",lambda:certify_market(contract,elf,selector=2,back_edge_limit=32))]
    if a.project is None:
        checks.append(("standalone",lambda:certify_market(contract,back_edge_limit=32)))
    for label,run in checks:
        try: _,report=run()
        except (ValueError,TypeError,KeyError,IndexError) as exc:
            report={"status":"inconclusive","reason":str(exc)}
        results[label]=report
        print(label,json.dumps(report),flush=True)
        (a.output/"selector2.json").write_text(json.dumps({"selector":2,**build,
              "core_elf_sha256":digest,"port_cli_project":a.project is not None,"scopes":results},indent=2)+"\n")
    assert results["linked"].get("elf_sha256")==digest,results
    assert all(r.get("claims")==dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved")
               and r["status"]=="proved" for r in results.values()),results
    if a.project is not None:
        write_scopes(a.output,2,digest,[results["linked"]])

if __name__=="__main__":
    main()
