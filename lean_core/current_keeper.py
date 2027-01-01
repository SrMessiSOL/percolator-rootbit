"""Keepers.OnePriceInASlot for the generated Rootbit price handler.

The first call only needs to get through the prefix and commit the slot.
Give the second call a fresh unrestricted prefix, with only the clock and
the stored slot shared between calls. This proves refusal even without the
remaining preconditions of either call. Assumes the decoded loader, clock
and sequential store semantics. Compilation and runtime remain external.
"""
from hashlib import sha256
import json

import z3 as z
from z3.z3util import get_vars

from current_core import UPSTREAM, CURRENT_COMPILER, verify_image
from backing_invariants import prove, require
from rootbit_observations import observations
from source_price import Price, required


def verify(project,lean):
    audit = lean/"Percolator/Audit/Keepers.lean"
    require("def OnePriceInASlot : Prop" in audit.read_text(),"missing keeper statement")
    build = json.loads((project/"build.json").read_bytes())
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["4"]
    verify_image(build,(project/"program.elf").read_bytes())
    raw = (project/"signed_update.root").read_bytes()
    digest = sha256(raw).hexdigest()
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER and
            row["generated"] and row["output"]=="signed_update.root" and
            row["source_sha256"]==digest==build["bindings"]["4"]["source"],"wrong keeper source")
    p = Price(raw.decode("ascii"))
    previous, stored = p.before_word(288),p.after_word(288)
    first = z.And(*p.domain,p.prefix)
    prove("Keepers signed price prefix",z.And(*p.domain),p.prefix==required(p))
    prove("Keepers first price commits the slot",first,stored==p.clock)

    # Substitute simultaneously. Leave the other fields, price and signers
    # of the second call arbitrary, even when unrelated to the first call.
    free = get_vars(p.prefix)
    require(any(v.eq(previous) for v in free) and any(v.eq(p.clock) for v in free),
            "not a slot predicate")
    changes = [(v,z.FreshConst(v.sort())) for v in free if not v.eq(previous) and not v.eq(p.clock)]
    second = z.substitute(p.prefix,(previous,stored),*changes)
    prove("Keepers.OnePriceInASlot",first,z.Not(second))
    # The same prefix must be satisfiable without the post-state link.
    unlinked = z.substitute(p.prefix,*changes)
    prove("Keepers old slot would admit a second price",z.And(first,unlinked),previous<p.clock)

    initial_flag = z.Int("repeat_possible")
    contract = observations(project,"one_price",2,
        {"slot":p.clock,"balances.key":p.meta["market"]["key"],
         "balances.last_slot":previous,"balances.second_allowed":initial_flag},
        {"balances.last_slot":stored,"balances.second_allowed":z.If(second,1,0)},None,
        z.And(first,initial_flag>=0,initial_flag<256),"Keepers.OnePriceInASlot")
    return dict(target="Percolator.Audit.Keepers.OnePriceInASlot",scope=__doc__,selector=4,
                audit_sha256=sha256(audit.read_bytes()).hexdigest(),source_sha256=digest,
                contracts=[contract],formal_equivalence=False)
