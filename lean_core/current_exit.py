"""Connect the generated Core 7 and 19 to the Rootbit balance contract.

This is the local step of Exit.AlwaysCanClose, on typed observations after
a valid load. The empty list of positions, SumsExact, the portfolio and
DEX records and vault coverage are premises. The three zero balances are
derived from the eight rows read by the withdrawal.
TokenInOrder, CanReceive, OnlyItSigns, the two capacity bounds, correct
clock reads and the semantics of the transfer and close primitives are
assumed. This does not prove those history facts or the ABI loader.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from source_close import Close
from source_lookup import parse
from source_market import fits


def bound(project, meta, rows, tag, name, entry, linked):
    data = (project/name).read_bytes()
    digest = sha256(data).hexdigest()
    row = rows[tag]
    require(row["output"] == name and row["generated"] and row["linked_only"] == linked
            and row["entry"] == entry and digest == row["source_sha256"] == meta["bindings"][tag]["source"],
            "exit binding " + tag)
    return data.decode("ascii"), digest


def sums_exact(w):
    # Accounts.sumOf ignores inactive rows. SumsExact also constrains
    # their stored fields, and those of occupied positions of side FLAT.
    from current_headers import COLUMNS
    rows = range(136,904,96)
    field = lambda at: w.before["portfolio",at,8]
    facts = []
    for at,offset,_ in COLUMNS:
        values = []
        for base in rows:
            occupied = field(base)%256!=0
            flat = field(base)/256%256==0
            value = field(base+offset)
            facts.append(z.Implies(z.Or(z.Not(occupied),flat),value==0))
            values.append(z.If(occupied,value,0))
        facts.append(field(at)==z.Sum(values))
    return z.And(*facts)


def zero_balances(w):
    return z.And(*(w.before["portfolio",at,8]==0 for at in (112,120,128)))


def verify(project):
    from current_withdraw import instantiate
    from rb.language import address
    from rootbit_observations import observations
    from source_payout import SPL

    meta = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(meta, (project/"program.elf").read_bytes())
    require(meta["reference"] == UPSTREAM and meta["compiler"] == CURRENT_COMPILER,
            "unexpected Core input")
    withdrawal, wsha = bound(project, meta, rows, "7", "lookup.root", "Withdraw.withdrawEntry", False)
    close, csha = bound(project, meta, rows, "19", "close_portfolio.root",
                         "ClosePortfolio.closePortfolioEntry", True)
    w, leg = parse(withdrawal, current=True, withdraw_all=True)
    domains,oks,_,active,_,_ = zip(*(instantiate(w,leg,i) for i in range(8)))
    c = Close(close)
    require(c.roles == [("portfolio", ("mut", "owned"), 904), ("beneficiary", ("signer", "mut"), 0)]
            and c.size == 1 and not c.written and not c.public
            and (c.debit, c.credit, c.refs[c.authority]) == ("portfolio", "beneficiary", ("portfolio", 40, 32)),
            "the owner receives the rent")
    slots = [136+96*i for i in range(8)]
    require(set(c.bytes) == {("portfolio", i) for i in slots}, "close must read every active byte")
    # No outstanding position, including a flat position with an unpaid gain.
    # The lookup interpreter rules out writes and loop-carried state. An
    # arbitrary inactive slot never asks for any market.
    prove("Exit inactive slot requires no lookup", z.And(*leg.domain, leg.row[0] == 0),
          z.And(leg.ok, z.Not(leg.look)))
    first = lambda i: w.before["portfolio", i, 8] % 256
    vault, received = z.Ints("exit_vault exit_received")
    owner = w.meta["owner"]
    rent = w.meta["portfolio"]["lamports"]
    free = w.before["portfolio", 104, 8]
    # The signed instructions fix the sentinel and account keys. In
    # particular no equality fixes free to a balance observed at signing.
    domain = z.And(*w.domain, *domains, w.signed, w.ix[0,1] == 7, w.ix[1,8] == MAX,
        *(w.meta[k]["key"] != int.from_bytes(address(SPL), "little") for k in w.meta),
        *(w.meta[k]["lamports"] > 0 for k in ("dex", "portfolio", "destination", "vault")),
        w.before["dex",0,4] == int.from_bytes(b"PDEX", "little"),
        w.before["portfolio",0,4] == int.from_bytes(b"PFLO", "little"),
        w.before["portfolio",8,32] == w.meta["dex"]["key"],
        w.before["portfolio",40,32] == owner["key"],
        w.before["dex",8,32] == w.meta["mint"]["key"],
        w.before["dex",40,32] == w.meta["vault"]["key"],
        *(first(i) == 0 for i in slots),
        sums_exact(w),
        fits(vault,8), fits(received,8), vault >= free, received+free <= MAX,
        owner["lamports"] + rent <= MAX)

    prove("Exit empty list implies no open position and zero sums", domain,
          z.And(z.Not(z.Or(*active)),zero_balances(w),*oks))

    # Substitution is simultaneous. In particular c.capital sees w.after,
    # never a fresh empty record or the original capital.
    require(set(c.before) == {k for k in w.after if k[0] == "portfolio"}, "portfolio layout")
    substitutions = [(v, w.after[k]) for k,v in c.before.items()]
    substitutions.extend((c.bytes["portfolio",i], w.after["portfolio",i,8] % 256) for i in slots)
    substitutions.extend((c.meta["beneficiary"][k], owner[k]) for k in ("key","lamports"))
    substitutions.extend((c.meta["portfolio"][k], w.meta["portfolio"][k]) for k in ("key","lamports"))
    substitutions.append((c.ix[0,1], z.IntVal(19)))
    def after_debit(expr):
        return z.substitute(expr, *substitutions)
    closes = after_debit(z.And(*c.domain, c.ok))
    refund = after_debit(c.credit_after)
    debit = w.after["portfolio",104,8]
    succeeds = z.And(w.ok, *oks, w.effects["PaysOut"], w.effects["frame"], w.qty == free,
                     fits(vault-w.qty,8), fits(received+w.qty,8), closes)
    prove("Exit ALL followed by owner close", domain, succeeds)

    # The native Rootbit contract describes only the observations in the
    # exit witness. Use its checked IR both for the postconditions and to
    # prove that its accepting paths cover the source domain.
    before = {"amount": w.ix[1,8], "balances.capital": free, "balances.vault": vault,
              "balances.received": received, "balances.rent": rent, "balances.refund": owner["lamports"],
              "balances.key": w.meta["portfolio"]["key"], "beneficiary.key": owner["key"]}
    paid = {"balances.capital": debit, "balances.vault": vault-w.qty,
            "balances.received": received+w.qty, "balances.refund": refund,
            "balances.rent": z.IntVal(0)}  # terminal close primitive
    report = observations(project, "always_can_close", 5, before, paid, "beneficiary",
                          domain, "Exit.AlwaysCanClose")
    for balance in (0, 37):
        prove("Exit balance " + str(balance), z.And(domain, free == balance), succeeds)

    # A close reading stale state must fail for a funded portfolio.
    stale = [(k,v) for k,v in substitutions if not k.eq(c.before["portfolio",104,8])]
    prove("Exit detects close on pre-withdrawal state", z.And(domain, free > 0),
          z.Not(z.substitute(c.ok, *stale)))
    return dict(selectors=[7,19], source_sha256={"7":wsha, "19":csha},
                contract=report,
                target="Percolator.Core.Audit.Exit.AlwaysCanClose", scope=__doc__,
                history_proved=False, formal_equivalence=False)
