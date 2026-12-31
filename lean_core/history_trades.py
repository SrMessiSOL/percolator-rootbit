"""Conditional cash and unpaid-claim induction for the three Core OfferCalls.

Audit.Trade and Audit.Takeover distinguish posted money from unpaid PnL.
Model the successful arithmetic of Impl.TradeBook, TradeMoney, TradeFill,
TradeRecords and Takeover. Bind it to the reviewed generated traversal,
physical market frame and terminal sums. Scalar callback refinement, CPI
and machine execution remain assumptions. Each prove checks SAT premises.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from backing_invariants import MAX, least, prove, require, words
from history_walk_funds import collect
import source_offer as offer
from source_walk import excess, layout, sat
from source_walk_close import LEAN


def trade_effect(vault_before, owed_before, vault_after, owed_after):
    return z.And(vault_after == vault_before, owed_after == owed_before)


def book():
    # Each trader settles before payBoth. The market collects even the
    # debt, which the final purse check will charge against initial cash.
    p, i, f, owed, lock, unpaid, raw, lost = z.Ints("pool ins fronted owed lock unpaid rawWon lost")
    won = least(raw, MAX - z.If(owed >= unpaid, owed, unpaid))
    absorbed = least(lost, unpaid + won)
    gain, loss = unpaid + won - absorbed, lost - absorbed
    used = least(lock, loss)
    debt = loss - used
    p1, i1, f1 = collect(p, i, f, used)
    p2, i2, f2 = collect(p1, i1, f1, debt)
    pending = owed + won - absorbed
    ok = z.And(words(p, i, f, owed, lock, unpaid, raw, lost, p1, i1, f1, p2, i2, f2),
               unpaid <= owed)
    prove("book: losses collected from lock and debt, claims reconciled", ok, z.And(
        words(gain, loss, debt, pending), pending - gain == owed - unpaid,
        gain - loss == unpaid + won - lost, p2 + i2 == p + i + loss,
        lock - used - debt == lock - loss))
    sat("WITNESS loss exhausts a claim, then lock, then requires cash",
        ok, unpaid > 0, raw == 0, used > 0, debt > 0)
    sat("MUTATION collecting debt twice credits too much", ok, debt > 0,
        p2 + i2 + debt > p + i + loss)


def pay_both():
    a, b, others, p, i, funds = z.Ints("gainA gainB otherClaims pool insurance poolFunds")
    active = z.Bool("active")
    owed = others + a + b
    paid = z.If(z.And(active, owed <= funds), a + b, 0)
    to_a = least(a, paid)
    to_b = paid - to_a
    from_pool = least(p, paid)
    loan = paid - from_pool
    left = p - from_pool + i - loan
    ok = z.And(words(a, b, others, owed, p, i, funds), p <= funds, funds <= p + i)
    prove("payBoth: both claims paid in full or both wait", ok, z.And(
        z.Or(z.And(to_a == a, to_b == b), z.And(to_a == 0, to_b == 0)),
        words(p - from_pool, i - loan, a - to_a, b - to_b, owed - paid),
        owed - paid == others + (a - to_a) + (b - to_b), left + to_a + to_b == p + i))
    sat("WITNESS simultaneous payout with insurance", ok, to_a > 0, to_b > 0, loan > 0)
    sat("MUTATION also counting claims as cash loses recorded money on payment",
        ok, paid > 0, left + paid + (owed - paid) < p + i + owed)

    # Op 15 requires up-to-date legs and no gain payable even in part.
    def refresh_due(claim):
        return z.If(active, z.If(owed <= funds, claim, excess(p, owed - claim)), 0)
    check = z.And(ok, active, refresh_due(a) == 0, refresh_due(b) == 0)
    prove("15 noPayableGain prevents a payout at the mark", check, paid == 0)
    sat("WITNESS both parties retain unpaid claims", check, a > 0, b > 0)


def fill():
    # The scalar inputs diff and fee are already rounded. The price is
    # the execution price after resolving price zero to the mark.
    price, mark, diff, fa, fb, reward = z.Ints("price mark diff buyerFee sellerFee reward")
    buyer = z.Bool("takerBuys")
    buy = z.If(mark <= price, diff, 0)
    sell = diff - buy
    gets_a, pays_a = sell, buy + fa
    gets_b, pays_b = buy, sell + fb
    received = z.If(buyer, gets_a, gets_b) + z.If(buyer, gets_b, gets_a)
    charged = z.If(buyer, pays_a, pays_b) + z.If(buyer, pays_b, pays_a)
    fees = reward + fa + fb
    ok = z.And(words(price, mark, diff, fa, fb, reward, pays_a, pays_b, fees),
               z.Implies(price == mark, diff == 0))
    prove("11/23 price differences cancel and both fees accrue exactly once", ok,
          z.And(received == diff, charged - received == fees - reward))
    sat("WITNESS seller is taker and receives the difference", ok, z.Not(buyer),
        price > mark, diff > 0, fa > 0, fb > 0)
    sat("MUTATION crediting only buyer fee loses money", ok, fb > 0,
        received - charged + fa < 0)

    # One position's cash after book and payBoth. place reserves at most
    # its original lock, available cash, and new maintenance margin.
    lock, loss, paid, mm, gain = z.Ints("oldLock loss paid maintenance gain")
    used = least(lock, loss)
    debt = loss - used
    cash = lock - used + paid
    keep = least(least(lock, cash), mm)
    freed = cash - keep
    domain = z.And(words(lock, loss, paid, mm, gain, cash), paid <= gain)
    prove("place: lock plus purse tally offsets the market transfer", domain, z.And(
        words(keep, freed, debt), keep <= mm,
        keep - lock + freed - debt == paid - loss,
        keep - lock + freed - debt + gain - paid == gain - loss))


def fills():
    # Induct on traded markets. Two signed purse changes are represented
    # by the sums of the two traders' four nonnegative tally columns.
    d, f, g, p, delta, claims, legs = z.Ints("debt freed gets pays marketAndLock claims legs")

    def invariant(debt, freed, gets, pays, balances, market_claims, leg_claims):
        return z.And(balances + freed - debt + gets - pays == 0, market_claims == leg_claims)

    prove("empty fill list", z.BoolVal(True), invariant(0, 0, 0, 0, 0, 0, 0))
    ih = invariant(d, f, g, p, delta, claims, legs)
    loss, paid, fees, transfer, old, gain = z.Ints("loss paid fees difference oldClaims gain")
    due, released = z.Ints("due released")
    # Instantiate book, payBoth, place and fee conclusions on the pair.
    market_change = loss - paid + fees
    lock_change = paid - loss - released + due
    claim_change = gain - old - paid
    step = z.And(ih, loss >= 0, paid >= 0, fees >= 0, transfer >= 0, old >= 0,
                 gain >= paid, due >= 0, released >= 0)
    prove("fill successor with both tallies and pending claims", step,
          invariant(d + due, f + released, g + transfer, p + transfer + fees,
                    delta + market_change + lock_change, claims + claim_change,
                    legs + (gain - paid) - old))

    cap, free, locked, mm, raw, unpaid = z.Ints("capital free lock mm raw unpaid")
    settled = cap - d + f + g - p
    prove("settle both purses after the last fill", z.And(ih, cap >= d, settled >= 0),
          z.And(delta + settled == cap, claims == legs))
    more = least(mm - locked, free)
    after = locked + more
    empty = z.And(after == 0, raw == 0, unpaid == 0)
    top = z.And(words(free, locked, mm, raw, unpaid), locked <= mm)
    prove("top-up successor and empty-row erasure conserve cash and claims", top, z.And(
        words(after, free - more), after <= mm,
        free - more + z.If(empty, 0, after) == free + locked, z.If(empty, 0, unpaid) == unpaid))
    sat("MUTATION clearing a flat leg with a pending claim destroys it",
        top, after == 0, raw == 0, unpaid > 0, z.Not(empty))


def takeover():
    # The share is floor(lock * gone / had). Its lower division bound
    # suffices. The nominal fee is a rounded input, as in TradeMoney.
    lock, had, gone, share, nominal = z.Ints("loserLock had gone share nominal")
    prove("15 proportional share cannot exceed lock",
          z.And(lock >= 0, had > 0, gone >= 0, gone <= had, share >= 0,
                share * had <= lock * gone), share <= lock, "QF_NIA")
    fee = least(nominal, share)
    # Current counters give zero trading result, noPayableGain rules
    # out gain payments, and the fill is at mark with trading fee zero.
    def position(cap, old, maintenance, receives):
        kept = least(old, maintenance)
        settled = cap + (old - kept) + receives
        more = least(maintenance - kept, settled)
        return settled - more, kept + more

    c, t, x, y, other = z.Ints("loserFree takerFree takerLock loserMM takerMM")
    lc, ll = position(c, lock - fee, y, 0)
    tc, tl = position(t, x, other, fee)
    ok = z.And(words(lock, nominal, share, c, t, x, y, other, lc, ll, tc, tl),
               share <= lock, c == 0)
    prove("15 liquidation fee paid exactly once, no reward deposit", ok, z.And(
        lc + ll + fee == c + lock, tc + tl == t + x + fee,
        lc + ll + tc + tl == c + lock + t + x))
    sat("WITNESS capped takeover fee and taker top-up", ok, nominal > share, fee > 0, tl > x)
    sat("MUTATION depositing takeover fee in reward pot creates money", ok, fee > 0,
        lc + ll + tc + tl + fee > c + lock + t + x)


def history():
    # The sum of settled purses + final locks + markets is unchanged by
    # fills and takeover. Add the unchanged complement exactly once.
    a, b, m, outside, da, db, vault = z.Ints("portfolioA portfolioB markets other deltaA deltaB vault")
    before = outside + a + b + m
    after = outside + (a + da) + (b + db) + (m - da - db)
    valid = z.And(a >= 0, b >= 0, m >= 0, outside >= 0, a + da >= 0, b + db >= 0,
                  m >= da + db, words(vault))
    prove("all attributable records including unchanged accounts", valid,
          trade_effect(vault, before, vault, after))
    v0, o0, v, o, v1, o1, tag = z.Ints("v0 o0 v o v1 o1 tag")
    accepted = z.Bool("accepted")
    initial = z.And(words(v0), o0 >= 0, o0 <= v0)
    def invariant(tokens, owed):
        return z.And(tokens == v0, owed == o0, owed <= tokens, tokens - owed == v0 - o0)
    prove("empty covered history", initial, invariant(v0, o0))
    relation = z.If(accepted, trade_effect(v, o, v1, o1), z.And(v1 == v, o1 == o))
    prove("covered history successor with exact surplus",
          z.And(initial, invariant(v, o), z.Or(tag == 11, tag == 15, tag == 23), relation),
          invariant(v1, o1))


def frame(tag, text):
    offer.shape(tag, text)
    lines = [s.strip() for s in text.splitlines()]
    group = "takeover_books" if tag == 15 else "trade_books"
    prefix = f"account {group} remaining group 16 market owned "
    size, fields = layout(next(s for s in lines if s.startswith(prefix)), prefix)
    names = ["realizedPool", "insurance", "totalPosPnl", "insFronted", "buffer", "rewardAccrued"]
    require(size == 472 and all(fields[k] == (360 + 8*j, 8) for j, k in enumerate(names)),
            "market money offsets")
    writes = [m[1] for s in lines if (m := re.match(r"market\.(\w+) = ", s))]
    require(writes == ["oiLong", "rawBasisLong", "oiShort", "rawBasisShort",
                       *names[:4], "activeLegs", "rewardAccrued", "premiumEwma",
                       "premiumSlot", "fundingOwed"], "bookWords frame")
    accounts = ("taker", "loser") if tag == 15 else ("bid", "ask")
    cash = (0, 4) if tag == 15 else (1, 6)
    terminal = []
    for j, account in enumerate(accounts):
        p = f"finish{j}"
        block = [f"var {p}sum{k}:u64 = 0" for k in range(3)] + [f"for {p}index in 0..8"]
        for k, offset in enumerate((224, 208, 216)):
            total, part = f"{p}sum{k}", f"{p}part{k}"
            block += [f"let {part}:u64 = load64({account}, {offset} + {p}index * 96)",
                      f"require {total} <= {MAX} - {part} else 34", f"{total} = {total} + {part}"]
        pos = lines.index(block[0])
        require(lines[pos:pos+len(block)+1] == block + ["done"], "terminal sum reduction")
        terminal += [f"{account}.cash = finishstate{cash[j]}", f"{account}.locked = {p}sum0",
                     f"{account}.mm = {p}sum1", f"{account}.im = {p}sum2"]
    require(lines[-9:] == terminal + ["accept"], "portfolio cash and lock projections")


def main(lean, project, out):
    head = subprocess.check_output(["git", "-C", str(lean), "rev-parse", "HEAD"], text=True).strip()
    build = json.loads((project / "build.json").read_bytes())
    inventory = json.loads((project / "inventory.json").read_bytes())
    require(head == build["reference"] == LEAN and build["complete"] is True
            and build["manual"] == [] and inventory["complete"] is True and not inventory["missing"]
            and build["generated"] == sorted({0, 2, *range(4, 18), 19, *range(21, 28)})
            and sha256((project / "program.elf").read_bytes()).hexdigest() == build["elf_sha256"],
            "expected complete 24-operation image")
    modules = json.loads((HERE / "port-offers.json").read_bytes())["modules"]
    reviewed = {}
    def read(name):
        data = (lean / name).read_bytes()
        require(data == subprocess.check_output(["git", "-C", str(lean), "show", "HEAD:" + name]), name)
        reviewed[name] = sha256(data).hexdigest()
        return data.decode()
    for name in ("Accounts", "Trade", "TradeOp11", "TradeOp23", "Takeover", "TakeoverWords"):
        read(f"Percolator/Core/Audit/{name}.lean")
    for tag, (module, pin) in offer.PINS.items():
        row = inventory["selectors"][str(tag)]
        spec = next(m for m in modules if m["output"] == module.lower() + ".root")
        support = {key: read(path) for key, path in spec["support"].items()}
        packed = json.dumps(support, ensure_ascii=False, sort_keys=True).encode()
        read(spec["handler"])
        data = (project / spec["output"]).read_bytes()
        require(row["generated"] is True and row["entry"] == module + ".entry"
                and row["output"] == spec["output"] and row["handler_sha256"] == reviewed[spec["handler"]]
                and row["support_sha256"] == sha256(packed).hexdigest()
                and sha256(data).hexdigest() == pin == row["source_sha256"]
                == build["bindings"][str(tag)]["source"], module)
        frame(tag, data.decode())
    traversal = offer.lemmas()
    book()
    pay_both()
    fill()
    fills()
    takeover()
    history()
    report = dict(reference=head, compiler=build["compiler"], elf_sha256=build["elf_sha256"],
                  source_sha256={str(t): p for t, (_, p) in offer.PINS.items()}, selectors=sorted(offer.PINS),
                  reviewed=reviewed, formal_equivalence=False, solver=z.get_version_string(),
                  status="proved", conserved=True,
                  scope="Conditional accounting for arbitrary finite histories of 11, 15 and 23",
                  traversal=traversal,
                  claims=["Full-or-zero gain payout, equal market and leg claim deltas",
                          "Both trade fees accrue, price transfer cancels, takeover fee goes to taker",
                          "Conservation of recorded cash through fills, top-ups and histories"],
                  assumptions=offer.ASSUMPTIONS + [
                      "Callbacks implement modeled successful arithmetic with correct rounded inputs",
                      "Valid lock totals, clean vacant rows, claims covered by totalPosPnl, stable ABI",
                      "15 current counters, no payable gains, positive basis, units taken at most held",
                      "Vault and outside records unchanged, initially covered ledger, failures roll back"],
                  excludes=["Full admission, pricing, margin eligibility, quantity selection, global Sane",
                            "Scalar callback refinement, CPI behavior, compiler, ELF and runtime execution"])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
