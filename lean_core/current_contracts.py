"""Index the Rootbit contracts checked on emitted operations in this build.

Each entry describes one projection. The same operation may have several.
A successful index gives no credit for a whole audit proposition or history.
"""
from hashlib import sha256
import json
from pathlib import Path

from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, require, verify_image


# File and declaration names in the upstream Core audit. These are scope
# labels for human review. The Lean inventory is checked independently.
PAY_IN = ("PayIn", "GoalGetsIt", "TokensArrive")
PAY_OUT = ("PotPayout", "OnlyThisPotPays", "TokensArrive")
TARGETS = {
    0: ("InitDex", "ExactlyThisDex", "ExactlyAnEmptyVault"),
    2: ("CreateMarket", "ExactlyAsAsked", "NothingElseChanges"),
    4: ("Cranks", "Price.Effect"), 5: ("Cranks", "NewPfl.Effect"),
    6: PAY_IN, 7: ("Exit", "AlwaysCanClose"), 8: PAY_IN, 9: PAY_OUT,
    10: ("Portfolio", "LocksAreSeparate"),
    11: ("TradeOp11", "OnlyIf", "WhatItDoes"),
    12: ("Portfolio", "MarketMoney"), 13: ("ClearPosition", "MyMoneyIsFree", "OnlyIf", "ItWorks"),
    14: ("Cranks", "WindDown.Effect"), 15: ("Takeover", "OnlyIf", "OnlyTheseAccounts"),
    16: ("Resolve", "ResolveCall.Effect"), 17: ("Resolve", "ClaimCall.Effect"),
    19: ("OwnerOps", "ClosePfl.Effect"), 21: PAY_OUT, 22: ("OwnerOps", "Matcher.Effect"),
    23: ("TradeOp23", "OnlyIf", "WhatItDoes"), 24: PAY_IN, 25: PAY_OUT,
    26: ("OwnerOps", "CloseMkt.Effect"), 27: ("CloseThin", "Effect"),
}


def collect(project, lean):
    def read(name):
        return json.loads((project/(name+".json")).read_bytes())

    build = read("build")
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"] == UPSTREAM and build["compiler"] == CURRENT_COMPILER, "contract build")
    sources, payout, walk = (read("current-"+name) for name in ("source","payout","walk"))
    for item in (sources,payout,walk):
        require((item["reference"], item["compiler"], item["elf_sha256"]) ==
                (UPSTREAM,CURRENT_COMPILER,build["elf_sha256"]) and item["formal_equivalence"] is False,
                "wrong contract report")
    checks = sources["checks"]
    rows = read("inventory")["selectors"]
    index, programs = {}, set()

    def add(key, module, digest, contract):
        row = rows[key]
        path = project/row["output"]
        require(path.parent == project and row["generated"] and
                sha256(path.read_bytes()).hexdigest() == row["source_sha256"] ==
                build["bindings"][key]["source"] == digest, "unbound operation " + key)
        name = contract["file"]
        spec = project/name
        result = contract["verification"]
        # Branching arithmetic specifications prove a different
        # assertion on each path instead of a shared ensures clause.
        branch_proofs = (module=="current_offer_call" and name in
            ("offer_call_units.root","offer_call_math.root","offer_call_basis.root",
             "offer_call_relation.root") and
            contract.get("admission_checked") and
            all(path["proofs"] for path in result["accepting_paths"]))
        require(spec.parent == project and spec.suffix == ".root" and spec != path and
                sha256(spec.read_bytes()).hexdigest() == contract["sha256"] ==
                sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() and
                result["status"] == "proved" and (result["properties"] or branch_proofs) and result["accepting_paths"],
                "incomplete contract " + name)
        programs.add(name)
        entry = index.setdefault(key, dict(source=path.name, source_sha256=digest, projections=[]))
        page, *declarations = TARGETS[7 if module == "current_exit" else int(key)]
        if module in ("current_payin","current_payout"):
            declarations += ["OnlyIf","Works"]
        if module == "current_genesis" and key=="0":
            declarations.append("Works")
        if module == "current_create":
            declarations += ["Works","MarginCoversFiveMoves"]
        if module == "current_resolve":
            declarations += ["ResolveCall.OnlyIf","ResolveCall.Works"]
        if module == "current_claims" and name=="claim_settle.root":
            declarations += ["ClaimCall.OnlyIf","ClaimCall.Works"]
        if module == "current_records":
            require(contract.get("admission_checked"),"missing admission check "+key)
            label = declarations[0].removesuffix("Effect")
            declarations.append(label+"Works")
            if page!="Cranks":
                declarations.append(label+"OnlyIf")
        if module == "current_walk_call":
            declarations = ["WholePortfolio","OnlyTheStateDecides"]
        if module == "current_offer_call":
            declarations = ["OnlyIf"]
        if module == "current_price_call":
            declarations = ["Price.Works","Price.Effect"]
        if module == "current_funding":
            declarations += ["Price.DownAndUpCancel", "Price.UpdatesAddUp"]
        if module == "current_trading" and key == "23":
            declarations.append("OnlyGoodAnswers")
        audit = "Percolator/Core/Audit/"+page+".lean"
        if module == "current_equity":
            audit = "Percolator/Core/Audit/Trade.lean"
            declarations = ["ExactCost","BothGainsOrNone","NoHiddenLoss","MoreNeedsAll"]
        if module == "current_premium":
            audit, declarations = "Percolator/Core/Audit/Trade.lean", ["PremiumMoves"]
        if module == "current_leavers":
            declarations = ["EverybodyCanLeave"]
        if module == "current_withdraw":
            audit = "Percolator/Core/Audit/WithdrawCollateral.lean"
            declarations = ["OnlyIf","Works","WorksWithoutPositions","YourFreeMoneyPays",
                            "TokensArrive","NothingElseChanges","LeavesTheInitialMargin"]
        if module == "current_takeover_path":
            declarations = ["Works"]
        if module == "current_offer_help":
            # The admission comparison at this point covers one
            # nonzero order, not the calling accounts or the scan.
            require(key=="15" and name in ("takeover_path_piece.root","takeover_move.root"),
                    "unexpected partial takeover contract")
            declarations = ["EveryPieceHelps","NoTinyPieces"]
        if module == "current_takeover":
            declarations = ["TakesWhatIsNeeded","NoTinyPieces","TheFee","OnlyThisPositionMoves"]
        if module == "current_keeper":
            audit, declarations = "Percolator/Audit/Keepers.lean", ["OnePriceInASlot"]
        lines = (lean/audit).read_text().splitlines()
        require(all(any(line.startswith("def "+decl+" ") for line in lines)
                    for decl in declarations), "unrecognized upstream declaration in "+page)
        entry["projections"].append(dict(model=module, contract=name, sha256=contract["sha256"],
                                         label=contract["label"], fields=contract["fields"],
                                         signers=contract["signers"], audit=audit, declarations=declarations,
                                         admission_checked=contract.get("admission_checked",False),
                                         stage_only=module in ("current_walk_call","current_offer_call",
                                                               "current_offer_help"),
                                         properties=result["properties"]))

    for label in ("current_create","current_resolve"):
        item = checks[label]
        add(str(item["selector"]),label,item["source_sha256"],item["contract"])
    for label in ("current_payin","current_records","current_genesis","current_offers"):
        for key,item in checks[label]["selectors"].items():
            add(key,label,item["source_sha256"],item["contract"])
            if key in ("11","15","23"):
                add(key,label,item["source_sha256"],item["market_order"])
            if key == "11":
                add(key,label,item["source_sha256"],item["seller_contract"])
    exits = checks["current_exit"]
    for key in ("7","19"):
        add(key,"current_exit",exits["source_sha256"][key],exits["contract"])
    for label,group in (("current_payout",payout),("current_walk",walk)):
        for key,contract in group["contracts"].items():
            add(key,label,group["source_sha256"][key],contract)
    claims = checks["current_claims"]
    require(len(claims["contracts"]) == 2, "missing settlement or leg erasure")
    for contract in claims["contracts"]:
        add(str(claims["selector"]),"current_claims",claims["source_sha256"],contract)
    require(sorted(map(int,index)) == TAGS, "missing Core contract projections")
    from current_price_history import verify as price_steps
    history = price_steps(project,lean)
    contract, second = history["contracts"]
    require(contract["sha256"] == second["sha256"] and contract["file"] == "price_authority.root"
            and sorted(map(int,history["selectors"])) == TAGS, "incomplete price step")
    programs.add(contract["file"])
    cross = dict(target=history["target"], contract=contract["file"], sha256=contract["sha256"],
                 fields=contract["fields"], report="current-price-history.json", history_proved=False)
    import current_lifetime, current_signers, current_trading, current_funding, current_consent
    import current_keeper, current_dex, current_premium, current_equity
    import current_takeover, current_lending, current_price_call
    import current_sane
    import current_offer_witness, current_slots
    import current_headline_price, current_walk_witness
    import current_settled_price, current_frames
    import current_pieces, current_gains_progress, current_thin
    import current_credit_witness
    import current_lent_return, current_isolation
    import current_orders
    import current_examples
    import current_inside, current_transfer_examples, current_trade_examples, current_portfolio_examples
    import current_flat
    import current_exit_route
    import current_walk_total, current_market_limits, current_answers, current_no_rug
    import current_affords
    import current_live
    import current_answered, current_trade_path, current_takeover_path, current_reached
    import current_booked, current_exit_path
    import current_route
    import current_exit_paid
    import current_offer_limits, current_sane_link, current_exit_link
    import current_history_path, current_exit_closure, current_exit_induction
    import current_offer_rounding, current_offer_help, current_exit_join, current_history_chain, current_tallied_chain
    import current_offer_state, current_sane_history, current_exit_history
    import current_release, current_lock, current_walk_call, current_offer_call, current_headers
    import current_withdraw, current_growth, current_leavers, current_tallied
    import current_count_trade, current_covered, current_vault, current_counts
    import current_walk_cash, current_trade_cash, current_internal
    internal = set()
    composed = {}
    steps, failures = [cross], []

    def record(name, result, contracts):
        refs = []
        for spec in contracts:
            file = spec["file"]
            require(sha256((project/file).read_bytes()).hexdigest() == spec["sha256"] ==
                    sha256(Path(__file__).with_name(file).read_bytes()).hexdigest() and
                    spec["verification"]["status"] == "proved" and
                    spec["verification"]["accepting_paths"], "invalid "+name+" contract")
            programs.add(file)
            refs.append(dict(contract=file, label=spec["label"], fields=spec["fields"], sha256=spec["sha256"]))
        require(refs and result["formal_equivalence"] is False, "missing "+name+" proofs")
        path = project/("current-"+name+".json")
        path.write_text(json.dumps(result,indent=2)+"\n")
        steps.append(dict(report=path.name, projections=refs, scope=result["scope"],
                          targets=result.get("targets",[result["target"]] if "target" in result else []),
                          history_proved=False))
        print("Rootbit obligations",name,len(refs),flush=True)

    signers = None
    try:
        signers = current_signers.verify(project)
        record("signers",signers,[signers["selectors"][k]["contract"] for k in ("7","9","21","25")])
    except Exception as error:
        failures.append(error)

    checks_to_run = [
        (current_lifetime,(project,lean,history)),
        (current_sane,(project,history)),
        (current_offer_witness,(project,history)),
        (current_slots,(project,history)),
        (current_headline_price,(project,history)),
        (current_walk_witness,(project,history)),
        (current_settled_price,(project,history)),
        (current_frames,(project,history)),
        (current_pieces,(project,history)),
        (current_gains_progress,(project,history)),
        (current_thin,(project,history)),
        (current_credit_witness,(project,history)),
        (current_lent_return,(project,history)),
        (current_isolation,(project,history)),
        (current_orders,(project,history)),
        (current_examples,(project,history)),
        (current_inside,(project,history)),
        (current_transfer_examples,(project,lean)),
        (current_trade_examples,(project,history)),
        (current_portfolio_examples,(project,history)),
        (current_flat,(project,history)),
        (current_exit_route,(project,history)),
        (current_walk_total,(project,history)),
        (current_market_limits,(project,history)),
        (current_answers,(project,history)),
        (current_affords,(project,history)),
        (current_live,(project,history)),
        (current_answered,(project,history)),
        (current_trade_path,(project,history)),
        (current_takeover_path,(project,history)),
        (current_release,(project,history)), (current_headers,(project,history)),
        (current_leavers,(project,)), (current_tallied,(project,history,walk)),
        (current_trading,(project,)), (current_equity,(project,)), (current_premium,(project,)),
        (current_vault,(project,history)), (current_count_trade,(project,history)),
        (current_walk_cash,(project,history)), (current_trade_cash,(project,history)),
        (current_internal,(project,history)),
        (current_covered,(project,)), (current_counts,(project,history)),
        (current_withdraw,(project,)), (current_growth,(project,history)),
        (current_takeover,(project,)), (current_lending,(project,history)),
        (current_price_call,(project,history)), (current_lock,(project,history)),
        (current_walk_call,(project,history)), (current_offer_call,(project,history)),
        (current_funding,(project,)), (current_keeper,(project,lean)),
        (current_no_rug,(project,history)),
    ]
    if signers is not None:
        checks_to_run.extend([(current_consent,(project,history,signers)),
                              (current_dex,(project,history,signers))])
    checks_to_run.append((current_route,(project,history)))
    checks_to_run.append((current_reached,(project,history)))
    checks_to_run.extend([(current_booked,(project,history)), (current_exit_path,(project,history))])
    checks_to_run.append((current_exit_paid,(project,history)))
    checks_to_run.extend([(current_offer_state,(project,history)), (current_sane_history,(project,history)),
                          (current_exit_history,(project,history))])
    checks_to_run.extend([(current_sane_link,(project,history)), (current_exit_link,(project,history))])
    checks_to_run.extend((module,(project,history)) for module in
                         (current_offer_limits,current_offer_rounding,current_offer_help,current_exit_join,current_history_chain,
                          current_history_path,current_tallied_chain,current_exit_closure,current_exit_induction))
    for module,args in checks_to_run:
        label = module.__name__
        try:
            item = module.verify(*args)
            if module in (current_trading,current_equity,current_premium):
                require(set(item["selectors"]) == {"11","23"}, "both trade paths required")
                contracts = []
                for key,source in item["selectors"].items():
                    require(source["contracts"],"empty trade check")
                    for spec in source["contracts"]:
                        add(key,label,source["source_sha256"],spec)
                        contracts.append(spec)
            elif module in (current_walk_call,current_offer_call):
                expected = {"10","12"} if module is current_walk_call else {"11","15","23"}
                require(set(item["selectors"])==expected,"wrong staged selectors "+label)
                contracts = item["contracts"]
                for key,row in item["selectors"].items():
                    require(row["contracts"] and all(s["admission_checked"] for s in row["contracts"]),
                            "missing stage check on "+key)
                    if module is current_walk_call:
                        cert = row["composition"]
                        require(cert["conditional_admission_both_ways"] and cert["rows"]==8
                                and cert["guard_pairs"]==sum(cert["calls"].values())
                                and cert["guard_pairs"]=={"10":131,"12":147}[key]
                                and cert["comparisons"]>0, "missing two-pass composition "+key)
                    if module is current_offer_call:
                        cert = row["composition"]
                        require(row["composed_source_guards"] and cert["guards"]==len(cert["ordered_guards"])
                                and cert["guards"]>0 and row["whole_call_admission"] is False,
                                "missing offer guard linkage "+key)
                    composed[key] = dict(kind="two_pass_substitution" if module is current_walk_call
                                         else "ordered_source_guards",
                                         report=label.replace("_","-",1)+".json",
                                         count=cert.get("guard_pairs",cert.get("guards")),
                                         source_sha256=row["source_sha256"])
                    for spec in row["contracts"]:
                        add(key,label,row["source_sha256"],spec)
            elif module is current_price_call:
                require(set(item["selectors"])=={"4"},"wrong price selector")
                row = item["selectors"]["4"]
                contracts = row["contracts"]
                require(len(contracts)==1 and contracts[0]["admission_checked"],"missing Price.Works")
                add("4",label,row["source_sha256"],contracts[0])
            elif module is current_growth:
                require(sorted(map(int,item["selectors"])) == TAGS, "missing growth selector")
                contracts = []
                for key,source in item["selectors"].items():
                    require(source["contracts"] and source["source_sha256"] == index[key]["source_sha256"],
                            "missing growth observation "+key)
                    contracts.extend(source["contracts"])
            else:
                contracts = item["contracts"]
                if "selector" in item:
                    for spec in contracts:
                        add(str(item["selector"]),label,item["source_sha256"],spec)
            if module in (current_walk_cash,current_trade_cash,current_internal):
                refs = item.get("source_sha256")
                if refs is None:
                    refs = {k:s["source_sha256"] for k,s in item["selectors"].items()}
                for key,digest in refs.items():
                    require(index[key]["source_sha256"]==digest and int(key) not in internal,
                            "unbound or duplicate redistribution "+key)
                    internal.add(int(key))
            record(label.removeprefix("current_"),item,contracts)
        except Exception as error:
            error.add_note(label)
            failures.append(error)
    if failures:
        raise ExceptionGroup("Core proof checks",failures)
    require(internal==current_vault.INTERNAL,"missing internal transfer proof")
    admission = sorted(int(k) for k,v in index.items()
                       if any(p["admission_checked"] and not p["stage_only"] for p in v["projections"]))
    staged = sorted(int(k) for k,v in index.items()
                    if any(p["admission_checked"] and p["stage_only"] for p in v["projections"]))
    require(staged==[10,11,12,15,23] and sorted(staged+admission)==TAGS,"missing stage checks")
    require(sorted(map(int,composed))==staged,"stage composition missing")
    print("Rootbit stage admission",staged,"composed",composed)
    require(admission==[0,2,4,5,6,7,8,9,13,14,16,17,19,21,22,24,25,26,27] and
            {p["contract"] for p in index["7"]["projections"] if p["admission_checked"]}==
            {"withdraw_margin.root","withdraw_position.root"},"missing bidirectional admission")
    print("Rootbit modeled admission",admission)
    links = json.loads(Path(__file__).with_name("contract_targets.json").read_bytes())
    require(programs == set(links), "unexpected or missing audit links "+str(programs ^ set(links)))
    ordered = {str(k):index[str(k)] for k in TAGS}
    report = dict(reference=UPSTREAM, compiler=CURRENT_COMPILER, elf_sha256=build["elf_sha256"],
                  scope=__doc__, formal_equivalence=False, selectors=ordered, contracts=sorted(programs),
                  related_audit_entries=links, admission_selectors=admission,
                  stage_admission_selectors=staged, stage_composition=composed, local_steps=steps)
    (project/"current-contracts.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Rootbit field projections", len(programs), "contracts on", len(index), "selectors", sorted(programs))
