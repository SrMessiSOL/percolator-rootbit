"""Independently generate and relink a record transform with tuple-valued calls."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"tools"),str(ROOT/"lean_core"),str(ROOT/"tests")]
from port_tuple import lower_tuple
from test_port_project import integrated, ir, FIELD_SHA, replace_sources

check = integrated.check


def generate(ref):
    src = ref/"Percolator/Core/Impl"
    data = dict(handler=(src/"NewPrice.lean").read_text(),
                constants=(ref/"Percolator/Layout.lean").read_text(),
                record_source=(ref/"Percolator/Records.lean").read_text(),
                dispatcher=(src.parent/"Program.lean").read_text(),
                support=[(src/n).read_text() for n in ("Funding.lean","Settle.lean")],
                profile=json.loads((ROOT/"lean_core/port-tuple-profile.json").read_text()))
    source = lower_tuple(**data)
    imports = json.dumps(dict(zip(("first","second"),reversed(data["support"]))))
    assert source==lower_tuple(**{**data,"support":imports})
    assert source.count("clock_slot()")==1 and "log64(4, now, value, 0, 0)" in source
    assert not any(n in source for n in ("Funding.","Scalar.","PErr."))
    for name,old,new in [
        ("handler","← arg 1","← arg 2"),
        ("handler","signer := true","signer := false"),
        ("handler","long.1, short.1","long.3, short.1"),
        ("handler","Scalar.add q","unknown q"),
        ("handler",".remShort m.remShort",".remLong m.remShort"),
        ("handler","⟨4, now, s.price","⟨3, now, s.price"),
        ("dispatcher","NewPrice.priceEntry)","NewPrice.missing)"),
        (0,"let skip := excess","let skip := unknown"),
        (1,"then a else b","then missing else b"),
    ]:
        changed = {**data,"support":list(data["support"])}
        module,key = (changed["support"],name) if type(name) is int else (changed,name)
        assert old in module[key], old
        module[key] = module[key].replace(old,new)
        try:
            lower_tuple(**changed)
        except ValueError:
            continue
        raise AssertionError(("accepted unsupported source",old))
    alt = {**data,"support":[data["support"][0].replace("* 100000000","* 70000000"),data["support"][1]],
           "handler":data["handler"].replace("⟨4, now, s.price","⟨59, now, s.price").replace("side ","scaleSide "),
           "constants":re.sub(r"(def updateOracle\s*: UInt8 := )4\b",r"\g<1>59",data["constants"])}
    variant = lower_tuple(**alt)
    assert "require tag == 59" in variant and "70000000" in variant and variant!=source
    return source


def main(ref,report,lean_elf=None):
    source = generate(ref)
    out = report/"generated-tuple"
    out.mkdir(exist_ok=True,parents=True)
    (out/"transform.root").write_text(source)
    print("Tuple lowering succeeded",len(source.splitlines()),"Rootbit lines",flush=True)
    routes,options = integrated.plan()
    previous, = [s for t,s in routes if t==4]
    assert ir.encode_typed(previous)[0]!=ir.encode_typed(source)[0]
    options["field_ranges"] = True
    peer = (report/"field-core.elf").read_bytes()
    assert sha256(peer).hexdigest()==FIELD_SHA and check.bundle(routes,**options)==peer
    mapping = {previous:source}
    routes = replace_sources(routes,mapping)
    options = replace_sources(options,mapping)
    image = check.bundle(routes,**options)
    assert image != peer
    (out/"candidate.elf").write_bytes(image)
    details = check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
    digest = sha256(image).hexdigest()
    assert details["elf_sha256"]==digest
    row, = [r for r in details["handlers"] if tuple(r["selectors"])==(4,)]
    assert {f["offset"] for f in row["direct_fields"]}=={280,288,304,312,424,432,448}
    linked = {k:options[k] for k in ("compact_predicates","signed_word","byte_stores",
              "skip_quotient_zeros","word_quotients","fused_borrow") if k in options}
    assert row["ir_sha256"]==sha256(ir.encode_typed(source,**linked)[0]).hexdigest()
    print("Linked price candidate",digest,flush=True)
    wallets = {x.pubkey():x for x in (check.Keypair() for _ in range(6))}
    payer,dex,pfl,owner,other,market = wallets
    pid = check.Pubkey.new_unique()
    histories = list(check.price_cases(dex,market,owner,other,pid,check.DEPOSIT,check.SLOT))
    assert len(histories)==86 and sum(failure is None for _,_,failure,_ in histories)==63
    peers = [("Rootbit control",peer)]
    if lean_elf is not None:
        peers.append(("Lean Core",check.reference(lean_elf)))
    for label,baseline in peers:
        for name,calls,failure,state in histories:
            check.replay(name,calls,failure,state,pid,wallets,payer,pfl,[image,baseline])
        print("Generated price vs",label,"and model: 86 signed histories",flush=True)
    result = dict(elf_sha256=digest,source_sha256=sha256(source.encode()).hexdigest(),control_sha256=FIELD_SHA,
                  peers=[label for label,_ in peers],commits=63,rollbacks=23,formal_equivalence=False)
    (out/"report.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
