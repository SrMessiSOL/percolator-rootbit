"""Compile generated grouped handlers independently before the full link."""
from pathlib import Path
import hashlib,json,sys,traceback
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent/"tools")]
from toolchain import use_rootbit
from port_offer_emit import generate
from port_project import read
use_rootbit()
from rb import ir


def main(lean,report):
    root=HERE.parent/"lean_core"
    common=json.loads(read(root,"port-project.json"))
    args=[read(lean,common[k]) for k in ("dispatcher","records","constants")]
    seen=set()
    for row in json.loads(read(root,"port-offers.json"))["modules"]:
        name=row["output"]
        print("Lowering",name,flush=True)
        try:
            mod=read(lean,row["handler"])
            support={k:read(lean,v) for k,v in row["support"].items()}
            profile=json.loads(read(root,row["profile"]))
            tag,source=generate(mod,*args,support,profile)
            (report/name).write_text(source)
            print("Generated",tag,len(source.splitlines()),hashlib.sha256(source.encode()).hexdigest(),flush=True)
            assert source.count("invoke(")==(tag==23)
            assert source.count("for fill_index in 0..")==1
            for changed in [mod.replace("Query.signer","Query.writable",1),mod.replace(" := stepCalc"," := wrong",1)]:
                assert changed!=mod
                try:
                    generate(changed,*args,support,profile)
                except ValueError:
                    pass
                else:
                    raise AssertionError("unreviewed change accepted")
            packed=ir.encode_typed(source,compact_predicates=True,signed_word=True)[0]
            print("Typed",tag,len(packed),hashlib.sha256(packed).hexdigest(),flush=True)
            seen.add(tag)
        except Exception:
            traceback.print_exc()
    assert seen=={11,15,23},seen


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
