"""Paid-money conservation for successful Core clear, resolve and claim.

Read Accounts.owedBy from the generated source's pre/post record cells.
The sums are unbounded integers. Gains, fronted insurance and reserve ratios
are not separate paid balances. The history may visit different records
at each step, provided each touched record is counted exactly once.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from backing_invariants import prove, require, words
from source_market import CheckedSource, fits
import source_claim as claim
import source_search as clear


ROUTES = {
    13: ("clear_position.root", "ClearPosition", "IxOp.clearDeadLeg"),
    16: ("resolve_market.root", "Resolve", "IxOp.resolveMarket"),
    17: ("claim_resolved.root", "Claim", "IxOp.claimResolved"),
}
POTS = (360, 368, 392, 400)


def resolution_effect(vault_before, owed_before, vault_after, owed_after):
    return z.And(vault_after == vault_before, owed_after == owed_before)


def balances(p, tag):
    market = claim.M if tag == 17 else "market"
    lanes = [(market, at, 8) for at in POTS]
    if tag != 16:
        lanes.extend(("portfolio", at, 8) for at in (104, 112))
    return tuple(z.Sum([cells[k] for k in lanes]) for cells in (p.before, p.after))


class Resolve(CheckedSource):
    """Interpret the nested checked HandOn branches on the single market."""
    def __init__(self, source):
        lines = clear.clean(source)
        super().__init__("\n".join(lines[:4] + ["log64(0, 0, 0, 0, 0)", "accept"]))
        require(self.roles == [("market", ("mut", "owned"), 472)] and
                self.size == 1 and set(self.ix) == {(0, 1)}, "Resolve ABI")
        frames, mutable = [], set()
        for line in lines[4:-2]:
            if line.startswith("if "):
                cond = self.expr(line[3:])
                require(z.is_bool(cond), line)
                frames.append((self.path, cond, set(self.env), False))
                self.path = z.And(self.path, cond)
            elif line in ("else", "end"):
                self.path, cond, scope, other = frames.pop()
                for name in self.env.keys() - scope:
                    del self.env[name]
                    mutable.discard(name)
                if line == "else":
                    require(not other, "duplicate else")
                    frames.append((self.path, cond, scope, True))
                    self.path = z.And(self.path, z.Not(cond))
            elif m := re.fullmatch(r"require (.+) else \d+", line):
                self.guard(self.expr(m[1]))
            elif m := re.fullmatch(r"(let|var) (\w+):u64 = (.+)", line):
                require(m[2] not in self.env, "shadowed local")
                self.env[m[2]] = self.expr(m[3])
                self.guard(fits(self.env[m[2]], 8))
                if m[1] == "var":
                    mutable.add(m[2])
            elif m := re.fullmatch(r"(market\.\w+|\w+) = (.+)", line):
                key, value = m[1], self.expr(m[2])
                if key in mutable:
                    self.guard(fits(value, 8))
                    self.env[key] = z.If(self.path, value, self.env[key])
                else:
                    loc = self.refs[key]
                    self.guard(fits(value, loc[2]))
                    self.written.add(loc)
                    self.after[loc] = z.If(self.path, value, self.after[loc])
            else:
                raise ValueError("unsupported Resolve statement " + line)
        require(not frames and lines[-2:] == ["log64(16, now, gains, 0, 0)", "accept"]
                and {"now", "gains"} <= self.env.keys(), "Resolve exit")
        writes = {("market", at, 8) for at in (*POTS, 384, 408, 416)}
        require(self.written == writes | {("market", 4, 1)}, "Resolve frame")
        self.ok = z.And(*self.constraints)

    def expr(self, text):
        # The market keys are opaque32, packed as four little-endian words.
        if m := re.fullmatch(r"is_zero\(market, (80|112|144), 32\) == ([01])", text):
            at = int(m[1])
            zero = z.And(*(self.after["market", at + i, 8] == 0 for i in range(0, 32, 8)))
            return zero if m[2] == "1" else z.Not(zero)
        return super().expr(text)


def resolve(source):
    p = Resolve(source)
    domain = z.And(*p.domain, p.ok)
    gains = p.before["market", 376, 8]
    pool = p.before["market", 360, 8]
    # Check both branches are reachable, including redistribution of cash.
    prove("16 outstanding gains retain the pool", z.And(domain, gains > 0, pool > 0),
          p.after["market", 360, 8] == pool)
    prove("16 final redistribution empties the pool", z.And(domain, gains == 0, pool > 0),
          p.after["market", 360, 8] == 0)
    old = "rewards = rewards + market.pool"
    require(source.count(old) == 1, "Resolve mutation target")
    bad = Resolve(source.replace(old, "rewards = rewards + 0"))
    before, after = balances(bad, 16)
    # Both executions accept the same inputs, with no insurer and one
    # nonempty pool. The altered source must lose exactly the pool.
    prove("16 MUTATION missing reward credit", z.And(domain, bad.ok, gains == 0, pool > 0,
          *(p.before["market", at, 8] == 0 for at in range(112, 144, 8))), before - after == pool)
    return p, domain


def route(tag, source):
    if tag == 13:
        clear.main(source)  # first hit, row bounds, floor, stores and mutations
        p = clear.Indexed(source)
        success = z.And(clear.contract(p)["domain"], p.ok)
        # The concrete last-row example in clear.main uses 25 maintenance
        # and 20 locked. Confirm its wrong credit changes paid money.
        bad = clear.Indexed(source.replace("portfolio.capital + locked", "portfolio.capital + mm"))
        old, new = balances(bad, tag)
        prove("13 MUTATION excess release", z.And(success, bad.ok, p.original[72] == 25,
              p.original[88] == 20), new == old + 5)
    elif tag == 16:
        p, success = resolve(source)
    else:
        claim.verify(source)  # checked widths, quotient bounds and complete frame
        claim.witness(source, "terminal")
        claim.witness(source, "nonterminal", terminal=False)
        claim.witness(source, "Conservation",
                      change=("resolution.pool - pay", "resolution.pool - 1"))
        p = claim.Claim(source)
        success = z.And(*p.domain, p.ok)
    before, after = balances(p, tag)
    if tag == 17:
        # Same exact subterms and bounds as source_claim.verify. Prove the
        # six-lane total for all bounded products and quotients independently.
        _, _, product, ratio = claim.promises(p)
        wide, quotient = z.Ints("wide quotient")

        def relax(term):
            return claim.linear(z.simplify(z.substitute(term, (ratio, quotient), (product, wide))))

        success = z.And(relax(success), 0 <= wide, wide <= claim.MAX**2,
                        0 <= quotient, quotient <= claim.MAX**2)
        after = relax(after)
    vault, rest = z.Ints("vault other_records")
    prove(f"{tag} paid money and outside frame", z.And(success, words(vault), rest >= 0),
          z.And(after >= 0, resolution_effect(vault, before, vault, after),
                resolution_effect(vault, rest + before, vault, rest + after)))


def history():
    v0, p0, v, p, v1, p1 = z.Ints("initialVault initialOwed vault owed nextVault nextOwed")
    initial = z.And(words(v0), 0 <= p0, p0 <= v0)

    def invariant(balance, paid):
        return z.And(balance == v0, paid == p0, paid <= balance, balance - paid == v0 - p0)

    prove("Resolution empty history", initial, invariant(v0, p0))
    prefix = z.And(initial, invariant(v, p))
    prove("Resolution arbitrary successor", z.And(prefix, resolution_effect(v, p, v1, p1)),
          invariant(v1, p1))
    prove("Resolution rollback to transaction entry", z.And(prefix, v1 == v, p1 == p),
          z.And(resolution_effect(v, p, v1, p1), invariant(v1, p1)))
    selected, rest = z.Ints("subset complement")
    prove("Resolution VaultCovers", z.And(prefix, selected >= 0, rest >= 0, selected + rest == p),
          selected <= v)


def main(lean, project, out):
    compiler = Path(os.environ["ROOTBIT_HOME"]).resolve()
    sys.path.insert(0, str(compiler))
    import rb
    from rb import ir
    from build_port import CANDIDATE, CURRENT_COMPILER
    from source_lookup import reviewed_source
    require(compiler in Path(rb.__file__).resolve().parents, "unexpected compiler")
    _, current = reviewed_source(project, compiler)  # complete 24-route candidate and exact ELF
    require(current, "candidate required")
    git = ["git", "-C", str(lean)]
    require(subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() == CANDIDATE,
            "wrong Core checkout")
    build = json.loads((project / "build.json").read_bytes())
    inventory = json.loads((project / "inventory.json").read_bytes())
    reviewed, sources = {}, {}
    shared = {"dispatcher": "Core/Program", "constants": "Layout", "records": "Records"}
    modules = [*shared.values(), "Core/Audit/Accounts", "Core/Audit/Never",
               "Core/Audit/ClearPosition", "Core/Audit/Resolve", "Core/Impl/ClearPosition",
               "Core/Impl/Resolve", "Core/Impl/Claim", "Core/Impl/HandOn"]
    for name in modules:
        path = f"Percolator/{name}.lean"
        data = (lean / path).read_bytes()
        require(data == subprocess.check_output(git + ["show", "HEAD:" + path]), path)
        reviewed[path] = sha256(data).hexdigest()
    for field, name in shared.items():
        require(inventory[field + "_sha256"] == reviewed[f"Percolator/{name}.lean"], name)
    for tag, (name, handler, op) in ROUTES.items():
        row = inventory["selectors"][str(tag)]
        raw = (project / name).read_bytes()
        digest = sha256(raw).hexdigest()
        support = reviewed["Percolator/Core/Impl/HandOn.lean"] if tag != 13 else None
        require(row["generated"] is True and not row["linked_only"] and row["output"] == name
                and row["operation"] == op and row["support_sha256"] == support
                and row["handler_sha256"] == reviewed[f"Percolator/Core/Impl/{handler}.lean"]
                and digest == row["source_sha256"] == build["bindings"][str(tag)]["source"],
                "unbound generated source " + name)
        source = raw.decode("utf8")
        require(ir.encode_typed(source)[0], "missing typed source")
        route(tag, source)
        sources[str(tag)] = digest
    history()
    report = dict(reference=CANDIDATE, compiler=CURRENT_COMPILER, elf_sha256=build["elf_sha256"],
                  selectors=list(ROUTES), source_sha256=sources, reviewed_sha256=reviewed,
                  solver=z.get_version_string(), status="proved", formal_equivalence=False,
                  scope=__doc__, conserved=True,
                  claims=["Exact paid total and vault surplus for arbitrary finite 13/16/17 histories",
                          "VaultCovers for every duplicate-free selection of records"],
                  negative_controls=["13 credit maintenance instead of lock", "16 omit pool credit",
                                     "17 debit one instead of the computed payout"],
                  assumptions=["One initially covered DEX with a complete finite ledger and stable roles",
                               "Distinct, writable, correctly owned records of this DEX, exact ABI and clock",
                               "Checked Rootbit semantics and the indexed search and claim models",
                               "Vault and other records unchanged, failed transactions restore entry state"],
                  excludes=["Other operations, arbitrary outside activity, global Sane or reachability",
                            "Lean refinement, compiler, ELF execution, runtime custody and rollback"])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")


if __name__ == "__main__":
    require(__debug__ and len(sys.argv) == 4, "expected Core checkout, project and report")
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
