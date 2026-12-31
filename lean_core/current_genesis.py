"""Native Rootbit observations of the generated InitDex and Price handlers.

InitDex covers the DEX record and rent at commit under source_init's canonical
PDA, funded DEX, funded non-native mint and CPI assumptions. Price uses
source_price's signed prefix on a loaded market. Only the indicated fields of
the candidate update are observed, so the result applies to accepted calls
without deciding later budget, funding or index checks. No claims about the
compiler, linked execution, rollback, history or vault backing.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import prove, require
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from rootbit_observations import observations
from source_init import Creation, promises
from source_price import Price, required


def initialize(project, source):
    p = Creation(source)
    allowed, effects = promises(p)
    domain = z.And(*p.domain, p.ok)
    prove("InitDex observation prerequisites", domain,
          z.And(allowed, effects["AddressOperands"], effects["CreationRequest"],
                effects["ExactlyThisDex"], effects["DirectWriteFrame"],
                effects["ConditionalRentAndConservation"]))
    fields = {"marker": (0,4), "vault_bump": (4,1), "decimals": (5,1), "consent": (6,1),
              "reserved": (7,1), "quote": (8,32), "vault_address": (40,32), "serial": (72,8)}

    def dex(data):
        return {"balances."+name: data["dex",at,width] for name,(at,width) in fields.items()}

    # Calculate the missing rent from the pre-state, independently of the
    # modeled transfer. A prefunded vault can already exceed the threshold.
    reserve = p.meta["vault"]["lamports"]
    minimum = z.If(p.factor == 2, 586*p.rate, 293*p.rate)
    missing = z.If(reserve < minimum, minimum-reserve, 0)
    before = {**dex(p.before), "balances.key": p.meta["dex"]["key"], "payer.key": p.meta["payer"]["key"],
              "bump": p.bump, "precision": p.before["mint",44,1], "allow_freeze": p.ix[1,1],
              "quote_mint": p.meta["mint"]["key"], "vault_key": p.meta["vault"]["key"],
              "balances.cash": p.meta["payer"]["lamports"], "balances.reserve": reserve, "missing": missing}
    after = {**dex(p.after), "balances.cash": p.cash, "balances.reserve": p.balance}
    return observations(project, "dex_creation", 12, before, after, "payer", domain,
                        "InitDex", signed_record=True)


def price(project, source):
    p = Price(source)
    prove("Price signed admission prefix", z.And(*p.domain), p.prefix == required(p))
    # Every successful call passed the prefix. Use this larger domain so
    # that observation equality is independent of the later arithmetic.
    fields = {"status": (4,1), "updater": (48,32), "mark": (280,8),
              "last_slot": (288,8), "premium": (296,8)}

    def market(data):
        return {"balances."+name: data["market",at,width] for name,(at,width) in fields.items()}

    before = {**market(p.before), "balances.key": p.meta["market"]["key"],
              "authority.key": p.meta["authority"]["key"], "slot": p.clock, "value": p.ix[1,8]}
    return observations(project, "oracle_mark", 6, before, market(p.after), "authority",
                        z.And(*p.domain, p.prefix), "Cranks.Price")


def verify(project):
    meta = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(meta, (project/"program.elf").read_bytes())
    require(meta["reference"] == UPSTREAM and meta["compiler"] == CURRENT_COMPILER, "genesis build")
    report = {}
    for key, name, op, entry, check in (
        ("0", "init_dex.root", "IxOp.initDex", "initDexEntry", initialize),
        ("4", "signed_update.root", "IxOp.updateOracle", "NewPrice.priceEntry", price),
    ):
        row = rows[key]
        raw = (project/name).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and not row["linked_only"] and row["output"] == name
                and row["operation"] == op and row["entry"] == entry
                and row["source_sha256"] == meta["bindings"][key]["source"] == digest,
                "genesis source binding " + key)
        report[key] = dict(source_sha256=digest, contract=check(project, raw.decode("ascii")))
    return dict(scope=__doc__, selectors=report, formal_equivalence=False)
