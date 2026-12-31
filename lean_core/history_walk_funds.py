"""Conditional paid-money induction for unsigned Core 10 and 12.

All sums over records and prefixes are mathematical integers. Each prove()
checks reachability and refutes a violation for arbitrary symbolic inputs.
The passes visit the same ordered list of distinct (leg, market) pairs.
First sum the releases and uncapped debts. On the second pass charge each
market and lock exactly once, then include the portfolio's capital once.
The history induction may choose different lists and operations every step.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

import z3 as z

sys.path.insert(0, str(Path(__file__).resolve().parent))
from backing_invariants import MAX, least, prove, require, words
import source_walk as walk
import source_walk_close as close


def walk_effect(vault_before, owed_before, vault_after, owed_after):
    """Guarantee on the touched set, or on all records under the outside frame."""
    return z.And(vault_after == vault_before, owed_after == owed_before)


def collect(pool, insurance, fronted, amount):
    back = least(fronted, amount)
    return pool + amount - back, insurance + back, fronted - back


def market():
    # Impl.Settle.collect and payGains in execution order. Neither the
    # fronted counter nor the outstanding PnL is part of Accounts.owedBy.
    pool, ins, lent, buf, fee = z.Ints("pool insurance fronted buffer rewardAccrued")
    lock, pay, gain, missing, lost_lock = z.Ints("fromLock payment paid missing forfeit")
    base = z.And(words(pool, ins, lent, buf, fee, lock, pay, gain, missing, lost_lock),
                 z.Or(missing == 0, lost_lock == 0))
    p, i, f = collect(pool, ins, lent, lock)
    loan = gain - least(p, gain)
    p1, i1, f1 = p - least(p, gain), i - loan, f + loan
    p2, i2, f2 = collect(p1, i1, f1, pay)
    draw = least(missing, buf)
    p3, i3, f3 = collect(p2, i2, f2, draw)
    b3 = buf - draw + lost_lock
    success = z.And(base, words(p, i, f, p1, i1, f1, p2, i2, f2, p3, i3, f3, b3))
    before, after = pool + ins + buf + fee, p3 + i3 + b3 + fee
    prove("market cash transfers telescope", success,
          after - before == lock + pay - gain + lost_lock)
    walk.sat("WITNESS insurance lends to pay a winner", success,
             loan > 0, pay == 0, lock == 0, missing == 0)
    walk.sat("WITNESS buffer falls short and repays insurance", success,
             missing > buf, buf > 0, f3 < f2, gain == 0)
    walk.sat("MUTATION omitted buffer debit creates money", success, draw > 0,
             after + draw - before > lock + pay - gain + lost_lock)


def row():
    # The signed, rounded result and amount payable are inputs. This is
    # universal over all successful policies paying between zero and gain.
    old, unpaid, result, mm, paid = z.Ints("oldLock unpaid result maintenance paid")
    free, spare = z.Ints("free spare")
    liquidate, spent = z.Bools("liquidate spent")
    gain = walk.excess(unpaid + result, 0)
    loss = walk.excess(0, unpaid + result)
    from_lock = least(old, loss)
    left, debt = old - from_lock, loss - from_lock
    keep = least(left, mm)
    release = left - keep + paid
    payment = least(free, debt)
    missing = debt - payment
    top = z.If(liquidate, 0, least(spare, mm - keep))
    domain = z.And(words(old, unpaid, gain, loss, mm, paid, free, spare, release), paid <= gain,
                   z.Implies(z.Not(liquidate), free >= debt),
                   z.Implies(spent, z.And(liquidate, missing == 0, gain == paid)))
    gone = z.Or(spent, missing > 0)
    forfeit = z.If(spent, keep, 0)
    new = z.If(gone, 0, keep + top)
    waiting = z.If(gone, 0, gain - paid)
    # A cleared flat row already has zero lock, maintenance and waiting.
    market_delta = from_lock + payment - paid + forfeit  # by market()
    charge = payment + top - release
    prove("second visit: recorded cash and trader worth", domain, z.And(
        words(new, waiting, debt, top, payment, missing, forfeit), top <= spare,
        z.Implies(missing > 0, z.And(liquidate, keep == 0, gain == 0, forfeit == 0)),
        market_delta + new - old == charge,
        new + waiting - old - unpaid == charge + result + missing - forfeit))
    walk.sat("WITNESS refresh pays partially and tops up", domain, z.Not(liquidate),
             paid > 0, gain > paid, top > 0, free == spare, spare == paid)
    walk.sat("MUTATION discarding a spent lock loses money", domain, spent, forfeit > 0,
             market_delta - forfeit + new - old < charge)
    walk.sat("MUTATION counting unpaid PnL creates cash", domain, z.Not(liquidate),
             unpaid == 0, waiting > 0, market_delta + new - old + waiting > charge)


def passes(tag, guards):
    # walk.accounting checks the first-pass successor, including saturation.
    domain, ok, allowed, funds, total = walk.decision(tag, guards, count_closes=tag == 12)
    prove(f"{tag} admission at the pass boundary", domain, ok == allowed)
    capital, releases = z.Ints("capital releases")
    entry = z.And(domain, ok, words(capital, releases), funds == capital + releases)
    budget = walk.excess(funds, total)
    seed = walk.excess(funds, least(total, MAX)) if tag == 10 else z.IntVal(0)
    # For 12 the source variable 'spare' instead counts closes. Its
    # *monetary* budget here is always zero, independently of that count.
    def invariant(r, d, topped, free, spare, delta, worth, net):
        return z.And(0 <= r, r <= releases, 0 <= d, d <= total,
                     words(free, spare, topped), free == walk.excess(funds, d),
                     spare == budget - topped, spare <= free,
                     delta == funds - free + topped - r, worth == delta + net)

    prove(f"{tag} empty prefix", entry, invariant(0, 0, 0, funds, seed, 0, 0, 0))
    r, d, topped, free, spare = z.Ints("seenR seenD topped remaining unspent")
    delta, worth, net = z.Ints("marketAndLockDelta lockAndUnpaidDelta booked")
    ih = invariant(r, d, topped, free, spare, delta, worth, net)
    release, debt, top, book = z.Ints("release debt top resultPlusMissingMinusForfeit")
    payment = least(free, debt)
    step = z.And(entry, ih, words(release, debt), r + release <= releases, d + debt <= total)
    # Derive the row's refresh precondition before using the row lemma.
    if tag == 10:
        prove("10 each visited debt is payable", step, free >= debt)
    else:
        prove("12 no monetary budget for top-ups", step, spare == 0)
    change = payment + top - release
    prove(f"{tag} prefix successor", z.And(step, 0 <= top, top <= spare),
          invariant(r + release, d + debt, topped + top, free - payment, spare - top,
                    delta + change, worth + change + book, net + book))

    # All release and debt terms occur exactly once in both passes. The
    # terminal reduction stores the sum of surviving locks in the header.
    done = z.And(entry, ih, r == releases, d == total)
    new_capital = spare if tag == 10 else 0
    vault, outside, local = z.Ints("vault outside marketsAndLocks")
    before = local + capital
    after = local + delta + new_capital
    prove(f"{tag} terminal cash and worth", z.And(done, words(vault), outside >= 0,
          local >= 0, local + delta >= 0), z.And(
              walk_effect(vault, before, vault, after),
              walk_effect(vault, outside + before, vault, outside + after),
              worth + new_capital - capital == net))
    if tag == 10:
        walk.sat("MUTATION returning free instead of spare double counts top-ups",
                 done, topped > 0, delta + free > capital)
    else:
        walk.sat("WITNESS capped debt with uncovered remainder", done, total > MAX, funds > 0)
        walk.sat("WITNESS exact tie", done, total == funds, total > 0)


def history():
    # One induction variable is an arbitrary finite history prefix. Its
    # summary is exact, including any initial surplus. Rejections rollback.
    v0, o0, v, o, v1, o1 = z.Ints("v0 owed0 v owed v1 owed1")
    n, tag = z.Ints("length op")
    accepted = z.Bool("accepted")
    initial = z.And(words(v0), 0 <= o0, o0 <= v0)

    def invariant(length, vault, owed):
        return z.And(length >= 0, vault == v0, owed == o0, owed <= vault,
                     vault - owed == v0 - o0)

    prove("empty covered history", initial, invariant(0, v0, o0))
    prefix = z.And(initial, invariant(n, v, o))
    transition = z.And(z.Or(tag == 10, tag == 12),
                       z.If(accepted, walk_effect(v, o, v1, o1), z.And(v1 == v, o1 == o)))
    prove("arbitrary history successor", z.And(prefix, transition),
          z.And(invariant(n + 1, v1, o1), o1 + v <= o + v1))
    selected, rest = z.Ints("nodupSelection complement")
    prove("every duplicate-free subset remains covered",
          z.And(prefix, selected >= 0, rest >= 0, o == selected + rest), selected <= v)
    walk.sat("MUTATION extra credit outside visited records breaks coverage",
             prefix, o == v, o < MAX, o + 1 > v)


def main(lean, project, out):
    head = subprocess.check_output(["git", "-C", str(lean), "rev-parse", "HEAD"], text=True).strip()
    build = json.loads((project / "build.json").read_bytes())
    inventory = json.loads((project / "inventory.json").read_bytes())
    require(head == build["reference"] == close.LEAN, "Lean revision")
    reviewed = {}
    for name in [*close.FILES, "Audit/Accounts", "Audit/Never", "Impl/Settle"]:
        path = lean / "Percolator/Core" / (name + ".lean")
        reviewed[name] = sha256(path.read_bytes()).hexdigest()
        if name in close.FILES:
            require(reviewed[name] == close.FILES[name], name)
        else:
            blob = subprocess.check_output(["git", "-C", str(lean), "show",
                                            "HEAD:Percolator/Core/" + name + ".lean"])
            require(sha256(blob).hexdigest() == reviewed[name], name)
    tags = sorted({0, 2, *range(4, 18), 19, *range(21, 28)})
    require(build["generated"] == tags and build["manual"] == [] and build["complete"] is True
            and inventory["complete"] is True and not inventory["missing"]
            and sha256((project / "program.elf").read_bytes()).hexdigest() == build["elf_sha256"],
            "complete generated build required")
    walk.lookup()
    walk.accounting()
    market()
    row()
    for tag, (name, pin) in close.PINS.items():
        item = inventory["selectors"][str(tag)]
        data = (project / name).read_bytes()
        require(item["generated"] is True and item["output"] == name
                and item["handler_sha256"] == reviewed["Impl/PortfolioWalk"]
                and sha256(data).hexdigest() == pin == item["source_sha256"]
                == build["bindings"][str(tag)]["source"], name)
        guards, tail = walk.parse(data.decode(), tag, count_closes=tag == 12)
        rows, valid, _, same = walk.terminal(tail, count_closes=tag == 12)
        prove(f"{tag} terminal lock and capital stores", z.And(rows, valid), same)
        if tag == 12:
            lines = [""] + [s.strip() for s in data.decode().splitlines()]
            close.purse(lines)
            close.operation(lines)
            close.frame(lines)
        passes(tag, guards)
    history()
    report = dict(reference=head, reviewed=reviewed, compiler=build["compiler"],
                  build_elf_sha256=build["elf_sha256"], solver=z.get_version_string(),
                  source_sha256={t: pin for t, (_, pin) in close.PINS.items()},
                  selectors=[10, 12], formal_equivalence=False, status="proved", conserved=True,
                  scope="Conditional induction over arbitrary finite histories of unsigned 10 and 12",
                  claims=["Market cash and per-leg worth identities", "Two-pass prefix conservation",
                          "Touched paid money unchanged, outside records and vault framed",
                          "Exact initial surplus and VaultCovers preserved on a finite complete ledger"],
                  assumptions=["Distinct stable roles, correct loader, source semantics and clock",
                               "Exact initial lock totals, empty and flat locks zero, complete distinct visits",
                               "Successful checked settlement as modeled, same inputs on both visits",
                               "10 callbacks implement the modeled payment, release and top-up formulas",
                               "12 successful conversions and arithmetic, directional broke legs, own OI*1000 fits",
                               "Fixed vault and outside records, rejection rolls back, initially covered ledger"],
                  excludes=["Admission, pricing, proof that all states remain Sane, other operations",
                            "Compiler, linked execution, actual rollback, Lean kernel refinement"])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
