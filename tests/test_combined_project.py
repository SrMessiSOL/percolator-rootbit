"""Link the extended CLI project and replay all four generated signed payout handlers."""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from test_port_project import replace_sources, integrated, ir, FIELD_SHA
from test_tuple import generate as price
from test_guarded_port import generate
from test_debit_port import generate as reward
from test_lookup_port import generate as collateral

check=integrated.check
PAYOUTS={7,9,21,25}
ALTERNATES=PAYOUTS|{4,10,12}


def generate_project(reference,report,candidate):
    """The linked inputs must be CLI project outputs, with no copied source fallback."""
    base=json.loads((report/"project/inventory.json").read_text())
    project=candidate/"project"
    command=[sys.executable,"-I",str(HERE.parent/"tools/port_cli.py"),"project",
             str(HERE.parent/"lean_core/port-project.json"),str(reference),"--additional",
             "port-payouts.json","--additional","port-tuple-candidate.json","--additional","port-walk.json","-o",str(project)]
    failure=subprocess.run(command,text=True,capture_output=True)
    assert failure.returncode==2 and "untranslated selectors:" in failure.stderr,failure
    assert not project.exists()
    subprocess.run([*command,"--inventory"],check=True)
    info=json.loads((project/"inventory.json").read_text())
    generated={int(tag):row for tag,row in info["selectors"].items() if row["generated"]}
    initial={int(tag):row for tag,row in base["selectors"].items() if row["generated"]}
    assert {0,2,5,6,8,13,14,16,17,19,22,24,26}<=initial.keys()
    assert generated.keys()-initial.keys()==ALTERNATES
    assert set(map(int,info["selectors"]))==integrated.SELECTORS
    assert info["missing"]==sorted(integrated.SELECTORS-generated.keys()) and not info["complete"]
    for key in ("records_sha256","constants_sha256","dispatcher_sha256"):
        assert base[key]==info[key]
    sources={}
    for tag,row in generated.items():
        original=base["selectors"][str(tag)]
        assert (row["entry"],row["operation"])==(original["entry"],original["operation"])
        raw=(project/row["output"]).read_bytes()
        assert sha256(raw).hexdigest()==row["source_sha256"]
        if tag in initial:
            assert row==initial[tag] and raw==(report/"project"/row["output"]).read_bytes()
        else:
            assert row["support_sha256"] and not row["linked_only"]
        sources[tag]=raw.decode()
    # Exercise individual commands and their negative controls independently.
    parts=generate(reference,candidate)
    parts[21]=reward(reference,candidate)
    parts[7]=collateral(reference,candidate)
    parts[4]=price(reference)
    assert len(set(parts.values()))==5
    from port_walk_emit import generate as walk
    core=reference/"Percolator/Core"
    inputs=[p.read_text() for p in (core/"Impl/PortfolioWalk.lean",core/"Compiled/Portfolio.lean",
            core/"Program.lean",core.parent/"Records.lean",core.parent/"Layout.lean",
            core/"Impl/Settle.lean",core/"Impl/Portfolio.lean")]
    profile=json.loads((HERE.parent/"lean_core/port-walk-profile.json").read_text())
    for instance in ("refresh","closeBroken"):
        tag,source=walk(*inputs,profile,instance)
        assert tag in (10,12) and tag not in parts
        parts[tag]=source
    assert parts=={tag:sources[tag] for tag in ALTERNATES}
    return sources


def main(reference, report, lean_elf=None):
    candidate=report/"combined"
    candidate.mkdir(parents=True,exist_ok=True)
    sources=generate_project(reference,report,candidate)
    routes,options=integrated.plan()
    manual_price,=[s for t,s in routes if t==4]
    mapping={}
    for tag in sources.keys()-ALTERNATES:
        original,=[s for t,s in routes if t==tag]
        assert ir.encode_typed(sources[tag])[0]==ir.encode_typed(original)[0]
        mapping[original]=sources[tag]
    assert {t for t,s in routes if s in mapping}==sources.keys()-ALTERNATES
    routes=replace_sources(routes,mapping)
    options=replace_sources(options,mapping)
    options["field_ranges"]=True
    control=(report/"field-core.elf").read_bytes()
    assert sha256(control).hexdigest()==FIELD_SHA
    assert check.bundle(routes,**options)==control

    # A one-to-many substitution must preserve every original transfer policy.
    originals={s for tag,s in routes if tag in PAYOUTS}
    assert len(originals)==2 and {t for t,s in routes if s in originals}==PAYOUTS
    for old in originals:
        options["trailing_inputs"].remove(old)
        writes=options["runtime_cpi_writes"].pop(old)
        for tag,src in routes:
            if src==old:
                options["trailing_inputs"].add(sources[tag])
                options["runtime_cpi_writes"][sources[tag]]=writes
    options=replace_sources(options,{manual_price:sources[4]})
    for operation in (10,12):
        manual,=[s for t,s in routes if t==operation]
        options=replace_sources(options,{manual:sources[operation]})
    routes=[(tag,sources.get(tag,src)) for tag,src in routes]
    assert all(src not in originals for _,src in routes)
    image=check.bundle(routes,**options)
    assert image!=control
    report_elf=check.check_bundle(routes,image,reads=True,fixed_regions=True,direct_fields=True,**options)
    digest=sha256(image).hexdigest()
    assert report_elf["elf_sha256"]==digest and image==check.bundle(routes,**options)
    rows=report_elf["handlers"]
    assert set().union(*(set(row["selectors"]) for row in rows))==integrated.SELECTORS
    encoding={k:options[k] for k in ("compact_predicates","signed_word","byte_stores",
              "skip_quotient_zeros","word_quotients","fused_borrow") if k in options}
    frames={7:("portfolio","capital",104,8),9:("market","insurance",368,8),
            21:("market","rewards",400,8),25:("market","buffer",392,8)}
    for tag,src in sources.items():
        body,=[row for row in rows if tag in row["selectors"]]
        assert body["ir_sha256"]==sha256(ir.encode_typed(src,**encoding)[0]).hexdigest(),tag
        if tag in PAYOUTS:
            assert tuple(body["selectors"])==(tag,) and len(body["lookups"] or [])==int(tag==7)
            writes=[(f["account"],f["field"],f["offset"],f["width"]) for f in body["direct_fields"]]
            assert writes==[frames[tag]],(tag,writes)
    (candidate/"candidate.elf").write_bytes(image)
    print("Generated payout candidate",len(image),digest,flush=True)

    peers=[("Rootbit control",control)]
    if lean_elf is not None:
        peers.append(("Lean Core",check.reference(lean_elf)))
    wallets={k.pubkey():k for k in (check.Keypair() for _ in range(6))}
    payer,dex,pfl,owner,other,market=wallets
    pid=check.Pubkey.new_unique()
    args=(dex,pfl,owner,other,market,pid,check.DEPOSIT,check.SLOT)
    histories=[case for case in check.market_cases(*args)
               if any(c.data and c.data[0] in PAYOUTS for c in case[1])]
    assert len(histories)==117 and sum(row[2] is None for row in histories)==34
    withdrawals=list(check.market_cases(*args,no_markets=True))
    seed,=[case for case in withdrawals if case[0]=="collateral exact margin"]
    withdrawals.extend(check.active_cases(seed,market,other,pid,check.DEPOSIT,check.SLOT))
    histories.extend(withdrawals)
    counts=len(histories),sum(row[2] is None for row in histories)
    assert counts==(196,78),counts
    for label,peer in peers:
        for name,calls,failure,state in histories:
            check.replay(name,calls,failure,state,pid,wallets,payer,pfl,[image,peer])
        print("Linked payouts vs",label,"and model: 196 signed histories",flush=True)
    prices=list(check.price_cases(dex,market,owner,other,pid,check.DEPOSIT,check.SLOT))
    assert len(prices)==86 and sum(f is None for _,_,f,_ in prices)==63
    for label,peer in peers:
        for name,calls,failure,state in prices:
            check.replay(name,calls,failure,state,pid,wallets,payer,pfl,[image,peer])
        print("Combined price vs",label,"and model: 86 signed histories",flush=True)
    costs=[]
    receipts,covered=integrated.economic_path(image,peers[-1][1],baseline=control if lean_elf else None,costs=costs)
    assert covered==integrated.SELECTORS and len(receipts)==len(costs)==86
    assert sum(rejected for _,rejected,*_ in costs)==4
    result=dict(elf_sha256=digest,control_sha256=FIELD_SHA,
                payout_sources={t:sha256(sources[t].encode()).hexdigest() for t in sorted(PAYOUTS)},
                peers=[name for name,_ in peers],generated=sorted(sources),manual=sorted(covered-sources.keys()),
                signed_price_histories=len(prices),signed_payout_histories=len(histories),transactions=86,commits=82,rollbacks=4,formal_equivalence=False)
    (candidate/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Generated linked payouts",result,flush=True)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
