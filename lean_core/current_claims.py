"""Selector 17 projections of Percolator.Core.Audit.Resolve.ClaimCall.Effect.

Use the actual CLI output interpreted by source_claim, including its selected
row addresses and checked share. The native contracts observe the balances
and the twelve clearing stores. They do not execute the handler's tail loop
or its u128 division. The source model checks those separately.
"""
from hashlib import sha256
import json
from pathlib import Path

import z3 as z

from current_core import CURRENT_COMPILER, UPSTREAM
from rootbit_observations import observations
from source_claim import Claim, M, P, MAX, linear, promises, prove, require, witness


def verify(project: Path):
    """Called by current_source after image, compiler and source_claim checks."""
    build = json.loads((project/"build.json").read_bytes())
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["17"]
    raw = (project/"claim_resolved.root").read_bytes()
    digest = sha256(raw).hexdigest()
    require(build["reference"] == UPSTREAM and build["compiler"] == CURRENT_COMPILER
            and 17 in build["generated"] and row["generated"] and not row["linked_only"]
            and row["operation"] == "IxOp.claimResolved" and row["entry"] == "Claim.claimEntry"
            and row["output"] == "claim_resolved.root"
            and digest == row["source_sha256"] == build["bindings"]["17"]["source"],
            "unbound claim_resolved.root")
    source = raw.decode("ascii")
    p = Claim(source)
    allowed, effects, product, ratio = promises(p)

    # As in source_claim.verify, replace only the exact shared wide terms.
    # Success for every bounded pair covers the actual product and quotient.
    wide, quotient = z.Ints("claim_product claim_quotient")

    def affine(expr):
        return linear(z.simplify(z.substitute(expr, (ratio, quotient), (product, wide))))

    domain = z.And(*p.domain, 0 <= wide, wide <= MAX**2, 0 <= quotient, quotient <= MAX**2)
    accepted = z.And(domain, affine(p.ok))
    pay = z.If(p.before[M, 416, 8] == 0, 0, quotient)
    prove("ClaimCall resolved payout", accepted, affine(p.env["pay"]) == pay)
    prove("ClaimCall contract coverage", z.And(domain, affine(allowed)), affine(p.ok))
    prove("ClaimCall position frame", accepted, affine(effects["Frame"]))

    def present(at):
        return z.If(z.Or(*(p.before[M, at+i, 8] != 0 for i in (0, 8, 16, 24))), 1, 0)

    fields = {"capital": (P,104,8), "gains": (M,376,8), "pool": (M,360,8),
              "cross": (M,368,8), "buffer": (M,392,8), "rewards": (M,400,8)}
    settle = observations(project, "claim_settle", 2,
        {"gain": p.leg[64,8], "pay": pay, "cross_key": present(112),
         "buffer_key": present(144), "reward_key": present(80),
         "balances.key": p.meta[M]["key"],
         **{"balances."+k: p.before[loc] for k,loc in fields.items()}},
        {"balances."+k: affine(p.after[loc]) for k,loc in fields.items()},
        None, accepted, "ClaimCall paid and settled")

    # The selected row starts at 136 + 96 * slot. Its first eight bytes
    # form one word and its market key occupies four little-endian words.
    # relative() rejects nonconstant offsets and out-of-row writes.
    names = ("flags", "serial", "market0", "market1", "market2", "market3",
             "basis", "index_value", "gain", "maintenance", "initial", "locked")
    require([at for at,_ in p.clear] == list(range(0,96,8)), "unexpected selected-row writes")
    flags = sum(p.leg[at,width] * 2**(8*at) for at,width in ((0,1),(1,1),(2,2),(4,4)))
    limbs = z.Ints("claim_key0 claim_key1 claim_key2 claim_key3")
    key_bytes = z.And(*(z.And(0 <= limb, limb <= MAX) for limb in limbs),
                     p.leg[16,32] == sum(limb * 2**(64*i) for i,limb in enumerate(limbs)))
    old = [flags, p.leg[8,8], *limbs, *(p.leg[at,8] for at in range(48,96,8))]
    clear = observations(project, "claim_clear", len(names),
        {"slot": p.ix[1,1], "balances.key": p.meta[P]["key"],
         **{"balances."+k: value for k,value in zip(names, old, strict=True)}},
        {"balances."+k: affine(value) for k,(_,value) in zip(names, p.clear, strict=True)},
        None, z.And(accepted, key_bytes), "ClaimCall selected position")

    # Concrete, unrelaxed quotient on an unsigned call with a positive payout.
    # Both the terminal and nonterminal paths must be feasible.
    for last in (True, False):
        witness(source, "ClaimCall unsigned positive payout", gain=5, numer=2, denom=3, terminal=last)
    return dict(selector=17, source_sha256=digest, scope=__doc__,
                target="Percolator.Core.Audit.Resolve.ClaimCall.Effect",
                contracts=[settle, clear], formal_equivalence=False,
                assumptions=["source_claim decoded ABI, distinct writable owned accounts",
                             "clock available, checked primitive semantics and sufficient compute"],
                limitations=["pay input justified by the source model, no native wide division proof",
                             "other positions and untouched fields rely on source_claim",
                             "no loader, compiler, ELF, rollback or history proof"])
