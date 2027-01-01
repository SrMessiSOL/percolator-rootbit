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
    12: ("Portfolio", "MarketMoney"), 13: ("ClearPosition", "MyMoneyIsFree"),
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
        require(spec.parent == project and spec.suffix == ".root" and spec != path and
                sha256(spec.read_bytes()).hexdigest() == contract["sha256"] ==
                sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() and
                result["status"] == "proved" and result["properties"] and result["accepting_paths"],
                "incomplete contract " + name)
        programs.add(name)
        entry = index.setdefault(key, dict(source=path.name, source_sha256=digest, projections=[]))
        page, *declarations = TARGETS[7 if module == "current_exit" else int(key)]
        if module == "current_funding":
            declarations += ["Price.DownAndUpCancel", "Price.UpdatesAddUp"]
        if module == "current_trading" and key == "23":
            declarations.append("OnlyGoodAnswers")
        audit = "Percolator/Core/Audit/"+page+".lean"
        if module == "current_keeper":
            audit, declarations = "Percolator/Audit/Keepers.lean", ["OnePriceInASlot"]
        lines = (lean/audit).read_text().splitlines()
        require(all(any(line.startswith("def "+decl+" ") for line in lines)
                    for decl in declarations), "unrecognized upstream declaration in "+page)
        entry["projections"].append(dict(model=module, contract=name, sha256=contract["sha256"],
                                         label=contract["label"], fields=contract["fields"],
                                         signers=contract["signers"], audit=audit, declarations=declarations,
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
    ordered = {str(k):index[str(k)] for k in TAGS}
    from current_price_history import verify as price_steps
    history = price_steps(project,lean)
    contract, second = history["contracts"]
    require(contract["sha256"] == second["sha256"] and contract["file"] == "price_authority.root"
            and sorted(map(int,history["selectors"])) == TAGS, "incomplete price step")
    programs.add(contract["file"])
    cross = dict(target=history["target"], contract=contract["file"], sha256=contract["sha256"],
                 fields=contract["fields"], report="current-price-history.json", history_proved=False)
    from current_lifetime import verify as lifetime
    from current_signers import verify as vault_signers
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
        steps.append(dict(report=path.name, projections=refs, history_proved=False))
        print("Rootbit obligations",name,len(refs),flush=True)

    try:
        lifetime_result = lifetime(project,lean,history)
        record("lifetime",lifetime_result,lifetime_result["contracts"])
    except Exception as error:
        failures.append(error)
    try:
        signers = vault_signers(project)
        record("signers",signers,[signers["selectors"][k]["contract"] for k in ("7","9","21","25")])
    except Exception as error:
        failures.append(error)
    try:
        from current_trading import verify as trades
        trading = trades(project)
        for key in ("11","23"):
            item = trading["selectors"][key]
            for spec in item["contracts"]:
                add(key,"current_trading",item["source_sha256"],spec)
        record("trading",trading,[s for item in trading["selectors"].values() for s in item["contracts"]])
    except Exception as error:
        failures.append(error)
    try:
        from current_funding import verify as funding_checks
        funding = funding_checks(project)
        for spec in funding["contracts"]:
            add("4","current_funding",funding["source_sha256"],spec)
        record("funding",funding,funding["contracts"])
    except Exception as error:
        failures.append(error)
    try:
        from current_consent import verify as owner_checks
        owners = owner_checks(project,history,signers)
        record("consent",owners,owners["contracts"])
    except Exception as error:
        failures.append(error)
    try:
        from current_keeper import verify as keeper_checks
        keeper = keeper_checks(project,lean)
        for spec in keeper["contracts"]:
            add("4","current_keeper",keeper["source_sha256"],spec)
        record("keeper",keeper,keeper["contracts"])
    except Exception as error:
        failures.append(error)
    if failures:
        raise ExceptionGroup("Core proof checks",failures)
    report = dict(reference=UPSTREAM, compiler=CURRENT_COMPILER, elf_sha256=build["elf_sha256"],
                  scope=__doc__, formal_equivalence=False, selectors=ordered, contracts=sorted(programs), local_steps=steps)
    (project/"current-contracts.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Rootbit field projections", len(programs), "contracts on", len(index), "selectors", sorted(programs))
