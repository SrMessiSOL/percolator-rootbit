"""Link a generated signed debit separately from the existing shared withdrawal handler."""
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from test_port_project import replace_sources, integrated, ir, FIELD_SHA
from test_debit_port import generate

check = integrated.check


def main(reference, report, lean_elf=None):
    project = report/"project"
    candidate = report/"generated-debit"
    src = generate(reference,candidate)
    info = json.loads((project/"inventory.json").read_text())
    done = {int(tag):row for tag,row in info["selectors"].items() if row["generated"]}
    assert set(done)=={0,2,5,6,8,13,14,16,17,19,22,24,26}
    routes, options = integrated.plan()
    mapping = {}
    for tag, row in done.items():
        original, = [s for t,s in routes if t==tag]
        raw = (project/row["output"]).read_bytes()
        assert sha256(raw).hexdigest()==row["source_sha256"]
        assert ir.encode_typed(raw.decode())[0]==ir.encode_typed(original)[0]
        mapping[original] = raw.decode()
    assert {t for t,s in routes if s in mapping}==set(done)
    routes = replace_sources(routes,mapping)
    options = replace_sources(options,mapping)
    options["field_ranges"] = True
    control = (report/"field-core.elf").read_bytes()
    assert sha256(control).hexdigest()==FIELD_SHA
    assert check.bundle(routes,**options)==control

    # One source covers three dispatch rows. Do not globally replace it.
    shared, = [s for t,s in routes if t==21]
    assert {t for t,s in routes if s==shared}=={9,21,25}
    assert shared in options["trailing_inputs"] and shared in options["runtime_cpi_writes"]
    assert src not in {s for _,s in routes}
    options["trailing_inputs"].add(src)
    options["runtime_cpi_writes"][src] = options["runtime_cpi_writes"][shared]
    routes = [(t,src if t==21 else s) for t,s in routes]
    assert {t for t,s in routes if s==shared}=={9,25}
    image = check.bundle(routes,**options)
    assert image!=control
    checked = check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
    digest = sha256(image).hexdigest()
    assert checked["elf_sha256"] == digest
    assert set().union(*(set(row["selectors"]) for row in checked["handlers"])) == integrated.SELECTORS
    assert sum(tuple(row["selectors"])==(21,) for row in checked["handlers"])==1
    assert image==check.bundle(routes,**options)
    (candidate/"candidate.elf").write_bytes(image)
    print("Distinct candidate ELF",len(image),digest,flush=True)

    peers = [("Rootbit control",control)]
    if lean_elf is not None:
        peers.append(("Lean Core",check.reference(lean_elf)))
    wallets={k.pubkey():k for k in (check.Keypair() for _ in range(6))}
    payer,dex,pfl,owner,other,market = wallets
    pid = check.Pubkey.new_unique()
    histories = [case for case in check.market_cases(dex,pfl,owner,other,market,pid,check.DEPOSIT,check.SLOT)
                 if case[0].split()[:2]==["payout","21"] or case[0]=="resolve then claim all"]
    assert len(histories)==34 and sum(row[2] is None for row in histories)==10
    for label, peer in peers:
        for name,calls,failure,state in histories:
            check.replay(name,calls,failure,state,pid,wallets,payer,pfl,[image,peer])
        print("Linked debit vs",label,"and model: 34 signed histories including resolution then claim",flush=True)

    costs=[]
    receipts, covered = integrated.economic_path(image,peers[-1][1],baseline=control if lean_elf else None,costs=costs)
    assert covered==integrated.SELECTORS and len(receipts)==len(costs)==86
    assert sum(rejected for _,rejected,*_ in costs)==4
    generated = sorted(set(done)|{21})
    result=dict(elf_sha256=digest, control_sha256=FIELD_SHA, debit_sha256=sha256(src.encode()).hexdigest(),
                peers=[name for name,_ in peers],generated=generated,manual=sorted(covered-set(generated)),
                transactions=86,commits=82,rollbacks=4,formal_equivalence=False)
    (candidate/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Generated linked candidate",result,flush=True)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
