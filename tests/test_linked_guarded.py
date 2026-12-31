"""Re-link three independently generated signed payouts into the complete program."""
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from test_port_project import replace_sources, integrated, ir, FIELD_SHA
from test_guarded_port import generate
from test_debit_port import generate as reward

check = integrated.check


def main(reference, report, lean_elf=None):
    project = report/"project"
    candidate = report/"generated-payouts"
    parts = generate(reference,candidate)
    parts[21] = reward(reference,candidate)
    assert set(parts)=={9,21,25} and len(set(parts.values()))==3
    info = json.loads((project/"inventory.json").read_text())
    done = {int(t):row for t,row in info["selectors"].items() if row["generated"]}
    assert {0,2,5,6,8,13,14,16,17,19,22,24,26}<=done.keys() and done.keys().isdisjoint(parts)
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

    shared, = {src for tag,src in routes if tag in parts}
    assert {tag for tag,src in routes if src==shared}==set(parts)
    options["trailing_inputs"].remove(shared)
    options["trailing_inputs"].update(parts.values())
    writable=options["runtime_cpi_writes"].pop(shared)
    options["runtime_cpi_writes"].update({src:writable for src in parts.values()})
    routes = [(t,parts.get(t,s)) for t,s in routes]
    assert all(s!=shared for _,s in routes)
    image = check.bundle(routes,**options)
    assert image!=control
    report_elf = check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
    digest = sha256(image).hexdigest()
    assert report_elf["elf_sha256"]==digest and image==check.bundle(routes,**options)
    rows=report_elf["handlers"]
    assert set().union(*(set(row["selectors"]) for row in rows))==integrated.SELECTORS
    linked_options={k:options[k] for k in ("compact_predicates","signed_word","byte_stores",
                    "skip_quotient_zeros","word_quotients","fused_borrow") if k in options}
    for tag,src in parts.items():
        body,=[row for row in rows if tuple(row["selectors"])==(tag,)]
        assert body["ir_sha256"]==sha256(ir.encode_typed(src,**linked_options)[0]).hexdigest()
    (candidate/"candidate.elf").write_bytes(image)
    print("Generated payout candidate",len(image),digest,flush=True)

    peers = [("Rootbit control",control)]
    if lean_elf is not None:
        peers.append(("Lean Core",check.reference(lean_elf)))
    wallets={k.pubkey():k for k in (check.Keypair() for _ in range(6))}
    payer,dex,pfl,owner,other,market=wallets
    pid=check.Pubkey.new_unique()
    histories = [case for case in check.market_cases(dex,pfl,owner,other,market,pid,check.DEPOSIT,check.SLOT)
                 if any(c.data and c.data[0] in parts for c in case[1])]
    assert len(histories)==117 and sum(row[2] is None for row in histories)==34
    for label,peer in peers:
        for name,calls,failure,state in histories:
            check.replay(name,calls,failure,state,pid,wallets,payer,pfl,[image,peer])
        print("Linked payouts vs",label,"and model: 117 signed histories",flush=True)

    costs=[]
    receipts, covered = integrated.economic_path(image,peers[-1][1],baseline=control if lean_elf else None,costs=costs)
    assert covered==integrated.SELECTORS and len(receipts)==len(costs)==86
    assert sum(rejected for _,rejected,*_ in costs)==4
    generated=sorted(done.keys()|parts.keys())
    result=dict(elf_sha256=digest,control_sha256=FIELD_SHA,
                payout_sources={t:sha256(s.encode()).hexdigest() for t,s in parts.items()},
                peers=[name for name,_ in peers],generated=generated,manual=sorted(covered-set(generated)),
                signed_payout_histories=len(histories),transactions=86,commits=82,rollbacks=4,formal_equivalence=False)
    (candidate/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Generated linked payouts",result,flush=True)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
