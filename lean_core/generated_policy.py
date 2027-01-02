"""Link policy for generated Core handlers. No handwritten programs are loaded.

The reviewed projects have 23 and 24 entries respectively. An explicit
projection preserves the negative control without the public close policy.
"""
from hashlib import sha256


# Placement order is distinct from sorted dispatch order. Preserve it so a
# change of how the policy is assembled leaves the linked bytes unchanged.
PLACEMENT = (2,4,5,6,7,8,9,10,12,13,14,16,17,21,22,24,25,11,19,26,0,15,23)
OPERATIONS = dict(zip(sorted(PLACEMENT), (
    "initDex", "createMarket", "updateOracle", "initPortfolio", "depositCollateral",
    "withdrawCollateral", "depositInsurance", "withdrawInsurance", "refreshLeg",
    "trade", "liquidate", "clearDeadLeg", "startWindDown", "takeover", "resolveMarket",
    "claimResolved", "closeAccount", "claimReward", "setPortfolioMatcher",
    "tradeWithMatcher", "depositBuffer", "withdrawBuffer", "closeMarket"), strict=True))
OPERATIONS[27]="closeEmptied"
CREDITS = (6,8,24)
DEBITS = (7,9,21,25)


def require(condition,message):
    if not condition:
        raise ValueError(message)


def errors():
    """Application ABI error numbers, including validation before an entry runs."""
    result={
        "instruction":"InvalidInstructionData", "accounts":"NotEnoughAccountKeys",
        "extra_accounts":"InvalidArgument", "pda.vault":"InvalidSeeds",
        "custom.31":"AccountNotRentExempt", "custom.32":"InvalidAccountData",
        "custom.33":"AccountAlreadyInitialized", "custom.34":"ArithmeticOverflow",
        "custom.35":"InvalidArgument", "custom.50":"InvalidInstructionData",
        "custom.51":"IllegalOwner", "alias":109, "duplicate.markets":109,
        "duplicate.books":"InvalidAccountData", "duplicate.trade_books":"InvalidArgument",
        "duplicate.takeover_books":"InvalidArgument", "target.instructions":"InvalidArgument",
        "alias.portfolio.exchange":"InvalidAccountData", "alias.ask.bid":"InvalidArgument",
        "alias.seller.buyer":"InvalidArgument", "alias.taker.loser":"InvalidArgument",
    }
    for name in ("authority.portfolio","context.portfolio","context.authority",
                 "authority.market","portfolio.resolution","beneficiary.portfolio"):
        result["alias."+name]=1
    for name in ("owner","portfolio","authority","market","payer","buyer","seller","beneficiary"):
        result["signer."+name]="MissingRequiredSignature"
    for name in ("spl","classic","system"):
        result["target."+name]="IncorrectProgramId"
    for name in ("dex","goal","markets","resolution","market","portfolio","exchange",
                 "bid","ask","first","second","loser","taker","context","mint"):
        result["owner."+name]="IllegalOwner"
        result["size."+name]="InvalidAccountData"
        if name not in ("markets","exchange","mint"):
            result["mut."+name]="InvalidAccountData"
    result["mut.beneficiary"]="InvalidAccountData"
    return result


def init_errors():
    roles=("dex","payer","mint","vault","classic","system")
    result={f"alias.{name}.{earlier}":"InvalidAccountData"
            for i,name in enumerate(roles) for earlier in roles[:i]}
    result.update({
        "signer.dex":"MissingRequiredSignature", "signer.payer":"MissingRequiredSignature",
        "mut.dex":"InvalidAccountData", "mut.payer":"InvalidAccountData", "mut.vault":"InvalidAccountData",
        "custom.32":"InvalidAccountData", "custom.33":"AccountAlreadyInitialized",
        "custom.50":"InvalidInstructionData",
    })
    return result


def plan(inventory,sources,*,projection=False):
    """Bind checked generated text to explicit permissions and compiler options."""
    require(type(projection) is bool,"invalid projection mode")
    rows={}
    for key,row in inventory["selectors"].items():
        require(type(key) is int or type(key) is str and key.isdecimal() and str(int(key))==key,
                "invalid selector")
        tag=int(key)
        require(tag not in rows,"duplicate selector")
        rows[tag]=row
    require(inventory["complete"] is (not projection)
            and inventory["missing"]==([27] if projection else []),"incompatible project status")
    current=27 in rows
    require(set(rows)==set(PLACEMENT)|({27} if current else set()) and (current or not projection),
            "unexpected dispatcher")
    if current:
        require(rows[27].get("operation")=="IxOp.closeEmptied"
                and rows[27].get("entry")=="ClosePortfolio.closeEmptiedEntry","unreviewed closure")
        if projection:
            require(rows[27].get("generated") is False and "output" not in rows[27],
                    "unexpected excluded selector")
        else:
            require(rows[27].get("output")=="close_emptied.root","unexpected public close output")
    placement=(*PLACEMENT,27) if current and not projection else PLACEMENT
    by_tag={}
    seen={}
    for tag in placement:
        row=rows[tag]
        require(row.get("generated") is True and row.get("operation")=="IxOp."+OPERATIONS[tag]
                and row.get("linked_only") is (tag in (19,26,27)),"unexpected export "+str(tag))
        name=row.get("output")
        require(name in sources,"missing source "+str(tag))
        source=sources[name]
        require(isinstance(source,str) and source and sha256(source.encode()).hexdigest()==row["source_sha256"],
                "modified source "+str(tag))
        require(source not in seen or (seen[source]==8 and tag==24),"unexpected shared source")
        by_tag[tag]=source
        seen[source]=tag
    require(by_tag[8]==by_tag[24] and rows[8]["output"]==rows[24]["output"]
            and {rows[t]["output"] for t in placement}==set(sources),"unexpected project outputs")
    options=dict(
        decode_first=True,typed_ranges=True,record_bounds=True,register_alloc=True,
        compact_math=True,compact_scan=True,compact_predicates=True,signed_word=True,
        reuse_literals=True,word_proofs=True,owner_before_size=True,packed_loads=True,
        prefix_loops=True,wide_ratio=True,tail_zero=True,group_fallback=True,
        private_spills=True,long_dispatch=True,field_ranges=True,
        dispatch_order=sorted(placement),errors=errors(),
        trailing_inputs={by_tag[t] for t in (*CREDITS,*DEBITS,11,15,23)},
        header_guards={by_tag[19]:2,by_tag[26]:2,by_tag[0]:1},
        handler_errors={by_tag[26]:{"mut.destination":"InvalidAccountData","alias.destination.market":1},
                        by_tag[0]:init_errors()},
        runtime_cpi_writes={by_tag[t]:("vault","source" if t in CREDITS else "destination")
                            for t in (*CREDITS,*DEBITS)},
    )
    if 27 in by_tag:
        options["header_guards"][by_tag[27]]=2
        # The dispatcher rejects a repeated loader record before the body
        # can check its distinct clause. Both portfolio entries declare 1
        # at dsl_entry. Inherit the shared alias.beneficiary.portfolio rule.
    return list(by_tag.items()),options
