"""Check the five Audit.CreateMarket predicates on the current selector 2 source.

Assume the declared account checks, exact sizes/count, rejection of aliases,
a successful clock read and ordinary atomic data writes. The checked subset
has no CPI or metadata writes. No claim about execution, reachability, the
compiler, the ELF or error precedence.
"""
from hashlib import sha256
import json
from pathlib import Path

import z3 as z

from backing_invariants import MAX, prove, require
from current_core import UPSTREAM
from source_market import CheckedSource, product_bounds, specification


def admission(p):
    """Compare source declarations with Call.Allowed on symbolic metadata."""
    count, length = z.Ints("meta_count ix_size")
    p.domain.extend((count >= 0, length >= 0))
    pid = p.symbol("pid", 32)
    p.loader_fields = count,length,pid
    keys = [m["key"] for m in p.meta.values()]
    checks = [count == len(p.roles), length == p.size, z.Distinct(*keys)]
    for role, flags, size in p.roles:
        m = p.meta[role]
        m["owner"] = p.symbol(role+".owner", 32)
        m["size"] = p.symbol(role+".size", 8)
        m["sign"], m["write"] = z.Bools(role+"_signed "+role+"_writable")
        if size:
            checks.append(m["size"] == size)
        if "owned" in flags:
            checks.append(m["owner"] == pid)
        if "signer" in flags:
            checks.append(m["sign"])
        if "mut" in flags:
            checks.append(m["write"])
    dex, market = p.meta["dex"], p.meta["market"]
    required = z.And(count == 4, length == 217, z.Distinct(*keys),
                     dex["write"], market["write"], market["sign"],
                     dex["owner"] == pid, market["owner"] == pid,
                     dex["size"] == 80, market["size"] == 472)
    return z.And(*checks), required


def covers(move, liq, mm):
    swing = z.IntVal(5)*move + (z.IntVal(12)*move*move + 9999)/10000
    return swing + liq + (liq*swing + 9999)/10000 <= mm


def allowed(p):
    """CreateMarket.Sound in the audit's term order, without extra fee bounds."""
    im, mm, liq, trade, move, oi, age, minimum, funding, front = (
        p.ix[1+8*i, 8] for i in range(10))
    reward, cross, rent = (p.ix[i, 32] for i in (81, 113, 177))
    cap = (funding / 2**32) % 65536
    number = p.before["dex", 72, 8]
    return z.And(p.ix[0, 1] == 2, p.meta["dex"]["lamports"] != 0,
                 p.before["dex", 0, 4] == int.from_bytes(b"PDEX", "little"),
                 p.before["dex", 8, 32] == p.meta["mint"]["key"],
                 p.meta["market"]["lamports"] != 0, p.before["market", 0, 4] == 0,
                 number > 0, number+1 < 2**64,
                 covers(move, liq, mm), mm+move <= im, im <= 10000,
                 1 <= move, move <= 1500, 1 <= age, age <= 1512000,
                 0 < minimum, minimum <= 10**17, 0 < oi, oi <= 10**13,
                 trade <= 1000, front <= 10000, p.ix[209, 8] <= 10000,
                 z.Or(funding == 0, z.And(1 <= cap, cap <= 1000)),
                 z.Or(trade == 0, reward != 0), z.Or(cross != 0, reward != 0), rent != 0)


def example(p, claim):
    # Proofs/CreateMarketExample.exampleTerms. Use the same word values,
    # owner and oracle key, initial market bytes, slot and next market number.
    owner = sum(7 << (64*i) for i in range(4))
    words = (1000, 500, 50, 5, 80, 1_000_000, 1_512_000, 1, 0, 5000)
    values = [2, *words, owner, owner, 0, owner, 100]
    fixed = [(p.ix[key], z.IntVal(v)) for key, v in zip(sorted(p.ix), values, strict=True)]
    s = z.SolverFor("QF_LIA")
    s.set(timeout=10000)
    s.add(z.simplify(z.substitute(z.And(*p.domain, claim), *fixed)))
    s.add(p.clock == 1, p.meta["oracle"]["key"] == owner, p.before["dex", 72, 8] == 7)
    s.add(p.meta["dex"]["lamports"] == 1, p.meta["market"]["lamports"] == 1)
    s.add(*(v == 0 for (role, _, _), v in p.before.items() if role == "market"))
    require(s.check() == z.sat, "CreateMarket.Example has no source witness")


def verify(project: Path):
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["2"]
    build = json.loads((project/"build.json").read_bytes())
    upstream = json.loads((project/"upstream.json").read_bytes())
    handler = "Percolator/Core/Impl/CreateMarket.lean"
    raw = (project/"create_market.root").read_bytes()
    digest = sha256(raw).hexdigest()
    require(build["reference"] == upstream["reference"] == UPSTREAM
            and row["generated"] and not row["linked_only"] and raw.startswith(b"program create_market\n")
            and row["handler_sha256"] == upstream["files"][handler]["normalized"]
            and row["entry"] == "CreateMarket.createEntry" and row["operation"] == "IxOp.createMarket"
            and row["output"] == "create_market.root"
            and digest == build["bindings"]["2"]["source"] == row["source_sha256"],
            "unbound CreateMarket source")
    p = CheckedSource(raw.decode("ascii"))
    # The renamed authorities and buffer rate keep their wire offsets. Reuse
    # the complete state specification, independent of the names of the fields.
    _, state, frame, _, square, product = specification(p)
    require(frame, "expected all 472 market bytes and only the DEX counter")
    loader, required = admission(p)
    accepts = z.And(loader, p.ok)
    audit = z.And(required, allowed(p))
    mm, liq, move = (p.after["market", at, 8] for at in (216, 224, 240))
    margin = z.And(move <= 1500, covers(move, liq, mm))

    # Relax both products. Their signs are unconditional for natural inputs.
    # Only assume the finite bounds where product_bounds establishes them.
    product_bounds()
    m, f, swing = z.Reals("step fee swing")
    prove("CreateMarket nonnegative products", z.And(m >= 0, f >= 0, swing >= 0),
          z.And(12*m*m >= 0, f*swing >= 0), "QF_NRA")
    x, y = z.Ints("move_square fee_swing")
    bounded = z.Implies(z.And(p.ix[33, 8] <= 1500, p.ix[17, 8] <= 10000),
                        z.And(x <= 27_000_000, y <= 102_000_000))
    domain = z.And(*p.domain, x >= 0, y >= 0, bounded)
    for name, claim in (("Works", accepts == audit),
                        ("ExactlyAsAsked and NothingElseChanges", z.Implies(accepts, state)),
                        ("MarginCoversFiveMoves", z.Implies(accepts, margin))):
        linear = z.substitute(claim, (product, y), (square, x))
        pending, seen = [linear], set()
        while pending:
            term = pending.pop()
            if term.get_id() in seen:
                continue
            seen.add(term.get_id())
            if z.is_mul(term):
                require(sum(not z.is_int_value(v) for v in term.children()) <= 1, term)
            pending.extend(term.children())
        prove("CreateMarket " + name, domain, linear)
    # A newly numbered market starts active and names the DEX
    # in the creation call. Never 2 uses only these consequences.
    creation = z.And(domain, z.substitute(accepts, (product,y), (square,x)))
    serial = p.before["dex",72,8]
    prove("Never new market identifies an existing DEX", creation, z.And(
        p.before["dex",0,4] == int.from_bytes(b"PDEX","little"),
        p.before["market",0,4] == 0, p.after["market",0,4] == int.from_bytes(b"MKTP","little"),
        p.after["market",16,32] == p.meta["dex"]["key"],
        p.after["market",4,1] == 0, p.after["market",8,8] == serial,
        serial > 0, serial < MAX, p.after["dex",72,8] == serial + 1))
    example(p, z.And(accepts, audit, state, margin))
    from rootbit_observations import observations
    fields = {"next_market": ("dex",72,8), "market_id": ("market",8,8),
              "last_slot": ("market",288,8), "status": ("market",4,1)}
    count,length,pid = p.loader_fields
    def clipped(v):
        # Invalid oversized inputs must still give a refusal. Each cut
        # is exact on the admitted domain by the product bounds above.
        return z.If(v<=MAX,v,MAX)
    args = {"tag":p.ix[0,1], "count":clipped(count), "size":clipped(length), "program_key":pid,
            "mint":p.meta["mint"]["key"], "oracle":p.meta["oracle"]["key"],
            "quote":p.before["dex",8,32], "market_sign":z.If(p.meta["market"]["sign"],1,0),
            "square":clipped(x), "adjustment":clipped((x+9999)/10000), "fee_times_swing":clipped(y),
            "cap":(p.ix[65,8]/2**32)%65536, "zero_key":z.IntVal(0),
            "reward":p.ix[81,32], "insurer":p.ix[113,32], "rent_key":p.ix[177,32],
            "buffer":p.ix[209,8]}
    for i,name in enumerate("im mm liq fee move interest age minimum funding front".split()):
        args[name] = p.ix[1+8*i,8]
    for role in ("dex","market"):
        args[role+"_rent"] = p.meta[role]["lamports"]
        args[role+"_marker"] = p.before[role,0,4]
        args[role+"_owner"] = p.meta[role]["owner"]
        args[role+"_size"] = p.meta[role]["size"]
        args[role+"_write"] = z.If(p.meta[role]["write"],1,0)
    contract = observations(project, "market_number", 5,
        {**args,"slot": p.clock, "balances.key": p.meta["dex"]["key"], "market.key": p.meta["market"]["key"],
         **{"balances."+k: p.before[loc] for k,loc in fields.items()}},
        {"balances."+k: p.after[loc] for k,loc in fields.items()}, "market",
        creation, "CreateMarket",
        admission=(domain,z.substitute(accepts,(product,y),(square,x))))
    return dict(selector=2, contract=contract, source_sha256=digest, audit="Percolator.Core.Audit.CreateMarket",
                scope=__doc__, formal_equivalence=False,
                checked=["Works", "ExactlyAsAsked", "MarginCoversFiveMoves",
                         "NothingElseChanges", "Example"])
