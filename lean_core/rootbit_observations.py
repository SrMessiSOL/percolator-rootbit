"""Use the pinned Rootbit verifier on observable fields of generated calls.

Each .root file is a specification program, never linked into the port.
First check its own postconditions with rb.verify. Then discharge a separate
totality and result equality obligation for the decoded handler on its audit
domain. A proof about the specification program alone gives no source credit.
"""
from hashlib import sha256
from pathlib import Path

import z3 as z
from rb import ir
from rb.language import Program
from rb.verify import paths, verify

from backing_invariants import prove, require


# Consumers specialize an induction rule using these exact source
# terms in the same verification process. No serialization of ASTs.
HISTORY = {}


def observations(project, name, count, before, after, signer, domain, label, *, signed_record=False,
                 admission=None):
    path = Path(__file__).with_name(name+".root")
    raw = path.read_bytes()
    program = Program(ir.encode(raw.decode("utf8")))
    report = verify(program)
    roles = {"balances", signer} if signer else {"balances"}
    expected_signers = roles if signed_record else roles - {"balances"}
    require(report["status"] == "proved"
            and len(program.contracts) == count and set(program.accounts) == roles
            and {role for role in roles if "signer" in program.accounts[role].flags} == expected_signers,
            "expected verified Rootbit contract " + name)
    alternatives, admitted = [], []
    for state in paths(program):
        require(set(after) == {"balances."+field for field in program.accounts["balances"].fields},
                "incomplete observation " + name)
        bind = [(state.initial[key], value) for key,value in before.items()]
        for key, value in state.initial.items():
            if key not in before:
                # Metadata not used by the contract. Fresh owners must be
                # in range, but are otherwise arbitrary.
                require(key in {role+".owner" for role in roles}, "unknown contract input " + key)
        owners = [state.initial[k] for k in sorted(role+".owner" for role in roles)]
        bounds = z.And(*(z.And(v >= 0, v < 2**256) for v in owners))
        accepts = z.substitute(z.And(*state.conditions), *bind)
        same = z.And(*(z.substitute(state.env[k], *bind) == value for k,value in after.items()))
        admitted.append(accepts)
        alternatives.append(z.And(accepts, same))
    require(alternatives, "no observation paths")
    if admission is not None:
        # Separately compare acceptance, without assuming success or
        # constraining any outputs. Typed signers come from the fixed ABI.
        inputs, accepted = admission
        prove(label+" Rootbit admission both ways",z.And(inputs,bounds),
              z.Or(*admitted)==accepted)
    agrees = z.Or(*alternatives)
    prove(label+" Rootbit observations", z.And(domain, bounds), agrees,
          timeout_ms=60_000 if name=="count_market" else 10_000)
    if name in ("sane_holdings","count_market","count_trade","vault_record",
                "lock_floor","buffer_floor","gain_funds"):
        HISTORY.setdefault(project,[]).append((name,label,dict(before),dict(after),agrees))
    (project/path.name).write_bytes(raw)
    return dict(file=path.name, sha256=sha256(raw).hexdigest(), verification=report,
                label=label, admission_checked=admission is not None, fields=sorted(after), signers=sorted(expected_signers))
