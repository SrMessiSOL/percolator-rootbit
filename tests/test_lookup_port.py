"""Generate, re-link and replay a signed transfer with trailing lookup checks."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PORT=HERE.parent
sys.path[:0]=[str(HERE),str(PORT/"tools"),str(PORT/"lean_core")]
from test_port_project import replace_sources, integrated, FIELD_SHA
from port_lookup import lower_lookup

check=integrated.check


def generate(lean,out):
    out.mkdir(parents=True,exist_ok=True)
    handler=lean/"Percolator/Core/Impl/WithdrawCollateral.lean"
    dispatcher=lean/"Percolator/Core/Program.lean"
    records=lean/"Percolator/Records.lean"
    constants=lean/"Percolator/Layout.lean"
    modules={"Percolator.Core."+name:(lean/"Percolator/Core"/(name.replace(".","/")+".lean")).read_text()
             for name in ("Compiled.Places","Impl.Position","Impl.Portfolio","Impl.Settle")}
    profile=PORT/"lean_core/port-lookup-debit.json"
    support=out/"modules.json"
    support.write_text(json.dumps(modules,ensure_ascii=False,sort_keys=True))
    target=out/"lookup.root"
    subprocess.run([sys.executable,"-I",str(PORT/"tools/port_cli.py"),str(handler),"--support",str(support),
                    "--dispatcher",str(dispatcher),"--records",str(records),"--constants",str(constants),
                    "--profile",str(profile),"-o",str(target)],check=True)
    src=target.read_text()
    assert "remaining lookup 248" in src and "for i in 0..8" in src
    assert "lookup found = markets[load_key(portfolio, base + 16)] size 472 else 122" in src
    assert "portfolio.capital = left" in src and 'sign_with(vault, ["dvlt", dex.key' in src
    data=dict(handler=handler.read_text(),record_source=records.read_text(),constants=constants.read_text(),
              support=support.read_text(),dispatcher=dispatcher.read_text(),profile=json.loads(profile.read_text()))
    assert lower_lookup(**data)==src
    for key,before,after in [
        ("handler","Scalar.sub v.free v.amount","Scalar.add v.free v.amount"),
        ("handler","placesRun_eq now","unused_eq now"),
        ("handler","programs := .classic","programs := .other"),
        ("handler","[.capital free]","[.totalLockedMm free]"),
        ("record_source","Leg.size * j","Leg.size + j"),
        ("support","placeReady () now (Rec.Portfolio.placeOff 7)","placeReady () now (Rec.Portfolio.placeOff 6)"),
        ("support","findTrailing (.field","missing (.field"),
        ("support","Rec.Leg.marketOff","Rec.Leg.entryKOff"),
        ("support","Scalar.add part extra","unknown part extra"),
        ("support","mulDivCeil units price","missing units price"),
        ("dispatcher","dsl_entry withdraw ","dsl_entry exactly withdraw ")]:
        changed=data[key].replace(before,after)
        assert changed!=data[key],before
        try:
            lower_lookup(**{**data,key:changed})
        except ValueError:
            continue
        raise AssertionError(("unsupported program accepted",before))
    changed=data["support"].replace("/ 2_000_000 + 1","/ 3_000_001 + 1")
    assert " / 3000001" in lower_lookup(**{**data,"support":changed}) and " / 2000000" in src
    alt=data["support"].replace("excess slot last ≤ maxAge","excess slot last < maxAge")
    assert lower_lookup(**{**data,"support":alt})!=src
    return src


def main(reference,report,lean_elf=None):
    candidate=report/"generated-lookup"
    src=generate(reference,candidate)
    routes,options=integrated.plan()
    options["field_ranges"]=True
    control=(report/"field-core.elf").read_bytes()
    assert sha256(control).hexdigest()==FIELD_SHA and check.bundle(routes,**options)==control
    original,=[body for tag,body in routes if tag==7]
    mapping={original:src}
    routes=replace_sources(routes,mapping)
    options=replace_sources(options,mapping)
    assert src in options["trailing_inputs"] and src in options["runtime_cpi_writes"]
    image=check.bundle(routes,**options)
    report_elf=check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
    digest=sha256(image).hexdigest()
    assert report_elf["elf_sha256"]==digest and image==check.bundle(routes,**options)
    row,=[h for h in report_elf["handlers"] if tuple(h["selectors"])==(7,)]
    assert len(row["lookups"])==1
    fields=[(f["account"],f["field"],f["offset"],f["width"]) for f in row["direct_fields"]]
    assert fields==[("portfolio","capital",104,8)]
    (candidate/"candidate.elf").write_bytes(image)
    print("Generated linked lookup",len(image),digest,flush=True)
    peers=[("Rootbit control",control)]
    if lean_elf is not None:
        peers.append(("Lean Core",check.reference(lean_elf)))
    wallets={k.pubkey():k for k in (check.Keypair() for _ in range(6))}
    payer,dex,pfl,owner,other,market=wallets
    pid=check.Pubkey.new_unique()
    histories=list(check.market_cases(dex,pfl,owner,other,market,pid,check.DEPOSIT,check.SLOT,no_markets=True))
    seed,=[case for case in histories if case[0]=="collateral exact margin"]
    histories.extend(check.active_cases(seed,market,other,pid,check.DEPOSIT,check.SLOT))
    counts=(len(histories),sum(failure is None for _,_,failure,_ in histories))
    assert counts==(79,44),counts
    for label,peer in peers:
        for name,calls,failure,state in histories:
            check.replay(name,calls,failure,state,pid,wallets,payer,pfl,[image,peer])
        print("Generated lookup vs",label,"and model: 79 signed histories",flush=True)
    costs=[]
    receipts,covered=integrated.economic_path(image,peers[-1][1],baseline=control if lean_elf else None,costs=costs)
    assert covered==integrated.SELECTORS and len(receipts)==len(costs)==86
    assert sum(rejected for _,rejected,*_ in costs)==4
    result=dict(elf_sha256=digest,source_sha256=sha256(src.encode()).hexdigest(),
                support_sha256=sha256((candidate/"modules.json").read_bytes()).hexdigest(),
                peers=[label for label,_ in peers],transactions=86,commits=82,rollbacks=4,
                lookup_histories=counts[0],formal_equivalence=False)
    (candidate/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Linked lookup",result)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
