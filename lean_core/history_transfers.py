"""Conditional induction over the seven generated transfer routes of abe5eed.

Fix one DEX, its ordinary classic SPL vault and its outstanding records.
Use the ABI, setup, lookup and product assumptions of source_credit,
source_lookup and source_payout. Assume distinct roles, account isolation,
valid stored PDA, OnlyItSigns, exact TransferChecked on funded accounts
and atomic rollback on failure. The outside balance in the induction sums
all counterparties, even when successive calls use different accounts.

This checks a projection of Audit/Accounts and Audit/Never. No claim about
other instructions, arbitrary outside activity, the compiler, ELF, runtime,
SPL implementation, chain reachability or equivalence to Lean.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from backing_invariants import prove, require, words
import source_credit as credit
import source_lookup as lookup
import source_payout as payout


SELECTORS = (6, 7, 8, 9, 21, 24, 25)
AUDIT = {
    "Accounts": ("owedBy", "VaultCovers"),
    "Never": ("signedAway", "VaultFallsOnlyForSigners", "RecordsFollowTheVault"),
    "PayIn": ("GoalGetsIt", "TokensArrive"),
    "WithdrawCollateral": ("YourFreeMoneyPays", "TokensArrive"),
    "PotPayout": ("OnlyThisPotPays", "TokensArrive"),
}


def transition(before_paid, after_paid, before_vault, after_vault, incoming, outgoing, signed_away):
    """One DEX, one committed transfer or a rolled-back operation."""
    return z.And(incoming >= 0, outgoing >= 0, signed_away >= 0,
                 z.Or(incoming == 0, outgoing == 0), outgoing <= signed_away,
                 after_paid - before_paid == incoming - outgoing,
                 after_vault - before_vault == incoming - outgoing)


def source_step(source, op):
    """Derive the record delta and signing party independently of the CPI."""
    if op in credit.TARGET:
        p = credit.Credit(source)
        domain = z.And(*p.domain)
        allowed, effects = credit.promises(p, op, current=True)
        role, offset, qty = "goal", credit.TARGET[op], p.payload[1]
        signer = p.signed
        example = p.ix[1, 8] == 10
    elif op == 7:
        # Rejection by any read-only scan iteration can only remove successes.
        # For existence use eight copies of the same inactive row.
        p, row = lookup.parse(source, True)
        domain, allowed, effects = z.And(*p.domain), p.allowed, p.effects
        role, offset, qty = "portfolio", 104, p.qty
        signer = z.And(p.signed, p.before[role, 40, 32] == p.meta["owner"]["key"])
        example = z.And(p.ix[1, 8] == 10, p.initial == 0, p.before[role, 112, 8] == 0,
                        *row.domain, row.ok, z.Not(row.active), z.Not(row.passed))
    else:
        p = payout.Payout(source)
        domain, allowed, effects, _, _ = payout.specification(p, op)
        key_at, offset = payout.POTS[op]
        role, qty = "market", p.payload[1]
        key = p.before[role, key_at, 32]
        signer = z.And(p.signed, key != 0, key == p.meta["authority"]["key"])
        example = payout.concrete(p, op, 10)

    # Audit/Accounts.owedBy in the physical record, including untouched
    # components in opaque regions. Never.signedAway uses the old owner for
    # a portfolio and the old authority of the *decreased pot* for a market.
    portfolio = op in (6, 7)
    lanes = (104, 112) if portfolio else (360, 368, 392, 400)
    old, new = (z.Sum([cells[role, at, 8] for at in lanes]) for cells in (p.before, p.after))
    held, left = (cells[role, offset, 8] for cells in (p.before, p.after))
    loss = old - new if portfolio else held - left
    away = 0 if op in credit.TARGET else z.If(z.And(signer, loss > 0), loss, 0)
    asked = p.ix[1, 8]
    amount = z.If(asked == 0, held, asked) if op == 21 else asked
    success = z.And(domain, p.ix[0, 1] == op, p.ok)
    return p, success, example, z.And(allowed, *effects.values(), signer), old, new, qty, amount, away


def route(source, op):
    prefix = f"Transfers {op} "
    p, success, example, valid, old, new, qty, amount, away = source_step(source, op)
    incoming, outgoing = (qty, 0) if op in credit.TARGET else (0, qty)
    # First prove the exact callee, metas, seed/bump where applicable,
    # amount, decimals, old signer, record stores and frame without funding.
    prove(prefix + "source, authority and payload", success,
          z.And(valid, qty == amount, qty > 0, new - old == incoming - outgoing,
                away == outgoing, new >= 0))

    v, outside, rest = z.Ints("vault counterparty other_records")
    v1, outside1 = v + incoming - outgoing, outside + outgoing - incoming
    funded = z.And(words(v, outside, v1, outside1), rest >= 0)
    paid, paid1 = rest + old, rest + new
    step = transition(paid, paid1, v, v1, incoming, outgoing, away)
    prove(prefix + "signed outflow and conservation", z.And(success, funded),
          z.And(step, v + outside == v1 + outside1, paid1 + v == paid + v1))
    # For any duplicate-free list, first remove the touched key. Use initial
    # coverage for the remaining list extended by that key exactly once.
    includes = z.Bool("includes_touched_record")
    covered = z.And(success, funded, paid <= v)
    prove(prefix + "VaultCovers for any subset", covered,
          z.And(paid1 <= v1, rest + z.If(includes, new, 0) <= v1))
    unsigned = z.substitute(p.ok, (p.signed, z.BoolVal(False)))
    witness = z.And(covered, example, z.Not(unsigned), rest > 0)
    payout.witness(prefix + "WITNESS funded and unsigned refusal", witness)
    if op == 21:
        payout.witness(prefix + "WITNESS zero requests full rewards",
                       covered, payout.concrete(p, op, 0), qty == 27)

    # A source mutation changes the actual CPI amount, leaving all ledger
    # stores alone. Reparse it and demand a concrete funded counterexample.
    require(source.count("u64(amount)") == 1, "unexpected transfer expression")
    _, ok, sample, _, before, after, moved, _, auth = source_step(
        source.replace("u64(amount)", "u64(1)"), op)
    inc, out = (moved, 0) if op in credit.TARGET else (0, moved)
    payout.witness(prefix + "MUTATION REJECTED wrong SPL amount",
                   ok, sample, words(v, outside, v + inc - out, outside + out - inc),
                   before <= v, z.Not(transition(before, after, v, v + inc - out, inc, out, auth)))
    if op not in credit.TARGET:
        payout.witness(prefix + "MUTATION REJECTED no signed loss", witness,
                       z.Not(transition(paid, paid1, v, v1, incoming, outgoing, 0)))


def history():
    p0, v0, e0 = z.Ints("initial_owed initial_vault initial_external")
    p, v, e = z.Ints("owed vault external")
    p1, v1, e1 = z.Ints("next_owed next_vault next_external")
    i, o, a = z.Ints("total_in total_out total_signed")
    di, do, da = z.Ints("incoming outgoing signed_loss")
    start = z.And(words(v0), 0 <= p0, p0 <= v0, e0 >= 0)

    def invariant(paid, vault, external, received, sent, signed):
        # Natural-number sums, never reduced modulo the machine word size.
        return z.And(start, words(vault), paid >= 0, paid <= vault, external >= 0,
                     received >= 0, sent >= 0, sent <= signed,
                     paid == p0 + received - sent, vault == v0 + received - sent,
                     external == e0 + sent - received)

    inv = invariant(p, v, e, i, o, a)
    prove("Transfers base", start, invariant(p0, v0, e0, 0, 0, 0))
    move = z.And(transition(p, p1, v, v1, di, do, da),
                 words(v1), p1 >= 0, e1 >= 0, e1 + v1 == e + v)
    prove("Transfers arbitrary successor", z.And(inv, move),
          invariant(p1, v1, e1, i + di, o + do, a + da))
    prove("Transfers any finite prefix", inv,
          z.And(v - p == v0 - p0, e + v == e0 + v0, v >= p, v0 + i <= v + a,
                z.Implies(a == 0, z.And(o == 0, v >= v0))))
    # Atomic abort restores the transaction's entry snapshot, even if a
    # prefix already executed successful CPIs. No committed counters advance.
    restored = z.And(p1 == p, v1 == v, e1 == e)
    prove("Transfers rollback", z.And(inv, restored),
          z.And(transition(p, p1, v, v1, 0, 0, 0), invariant(p1, v1, e1, i, o, a)))
    solver = z.SolverFor("QF_LIA")
    solver.set(timeout=10000)
    for label, check in (
        ("mixed history", z.And(di > 0, o > 0, i > 0)),
        ("withdrawal after deposit", z.And(do > 0, i > 0)),
        ("MUTATION REJECTED rollback leaked tokens",
         z.And(do > 0, z.Not(transition(p, p, v, v1, 0, 0, 0)))),
        ("MUTATION REJECTED dropped cumulative authorization",
         z.And(do > 0, z.Not(invariant(p1, v1, e1, i + di, o + do, a))))):
        solver.reset()
        solver.add(inv, move, check)
        require(solver.check() == z.sat, "missing history witness " + label)
        print("Transfers WITNESS", label)


def main(lean, project, output):
    compiler = Path(os.environ["ROOTBIT_HOME"]).resolve()
    sys.path.insert(0, str(compiler))
    import rb
    from build_port import CANDIDATE, CURRENT_COMPILER
    require(compiler in Path(rb.__file__).resolve().parents, "unexpected compiler")
    git = ["git", "-C", str(lean)]
    require(subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() == CANDIDATE,
            "wrong Lean checkout")
    audit = {}
    for name, definitions in AUDIT.items():
        path = f"Percolator/Core/Audit/{name}.lean"
        raw = (lean / path).read_bytes()
        require(raw == subprocess.check_output(git + ["show", "HEAD:" + path])
                and all(f"def {d} " in raw.decode("utf8") for d in definitions), path)
        audit[path] = sha256(raw).hexdigest()
    _, current = lookup.reviewed_source(project, compiler)
    require(current, "expected the reviewed candidate")
    build = json.loads((project / "build.json").read_text())
    rows = json.loads((project / "inventory.json").read_text())["selectors"]
    sources = {}
    for op in SELECTORS:
        row = rows[str(op)]
        path = (project / row["output"]).resolve()
        require(path.parent == project and row["generated"] and not row["linked_only"],
                "missing generated transfer source")
        raw = path.read_bytes()
        digest = sha256(raw).hexdigest()
        require(digest == row["source_sha256"] == build["bindings"][str(op)]["source"],
                "transfer source mismatch")
        sources[str(op)] = digest
        route(raw.decode("utf8"), op)
    history()
    report = dict(reference=CANDIDATE, compiler=CURRENT_COMPILER, elf_sha256=build["elf_sha256"],
                  source_sha256=sources, audit_sha256=audit, selectors=list(SELECTORS),
                  status="proved", signed_outflow=True, conserved=True, formal_equivalence=False,
                  scope="Induction over the listed transfers and atomic aborts for one covered DEX",
                  assumptions=__doc__)
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")


if __name__ == "__main__":
    require(__debug__ and len(sys.argv) == 4, "expected Lean checkout, project and report")
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
