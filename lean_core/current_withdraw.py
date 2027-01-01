"""Core 7, signed withdrawals including the ALL sentinel.

Read all eight positions from the same 904-byte portfolio used for the
debit. Each slot has its own lookup result and arithmetic cuts. Assume the
lookup primitive, fixed ABI and loader, the checked quotient contracts of
source_lookup and a funded classic SPL payment. Stored initial and locked
totals are observed here. The step from cached sums to current margins
uses the SumsExact clause of Sane as a premise. Wrapped SOL account semantics remain external.
"""
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_exit import bound
from rootbit_observations import observations
from source_lookup import FLAG, parse


def instantiate(p, leg, slot):
    base = 136 + 96 * slot
    header = p.before["portfolio",base,8]
    replacements = [(leg.row[0],header % 256), (leg.row[1],header / 256 % 256)]
    for offset in (48,56,72,80,88):
        replacements.append((leg.row[offset],p.before["portfolio",base+offset,8]))
    for var in (*leg.m.values(),leg.meta["found"]["lamports"],leg.passed,
                leg.cut,leg.value,leg.mm,leg.im):
        replacements.append((var,z.FreshConst(var.sort())))
    def at(expr):
        return z.substitute(expr,*replacements)
    # No substitution for the clock. All eight rows see the same slot.
    return tuple(at(v) for v in (z.And(*leg.domain),leg.ok,leg.allowed,leg.active,
                                z.If(leg.active,leg.required_im,0),leg.row[80]))


def verify(project):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,"withdraw build")
    source, digest = bound(project,build,rows,"7","lookup.root","Withdraw.withdrawEntry",False)
    p, leg = parse(source,current=True,withdraw_all=True)
    domain = z.And(*p.domain)
    prove("Withdraw fixed guards",domain,p.ok==p.allowed)
    domains,oks,allowed,active,margins,cached = zip(*(instantiate(p,leg,i) for i in range(8)))
    for i,(bounds,ok,spec) in enumerate(zip(domains,oks,allowed,strict=True)):
        prove("Withdraw bound row "+str(i),bounds,ok==spec)
        # SumsExact requires a zero cached margin at an inactive or flat slot.
        empty = z.Implies(z.Not(active[i]),cached[i]==0)
        prove("Withdraw current margin "+str(i),z.And(bounds,ok,empty),margins[i]==cached[i])
    # Instantiate the eight equalities just proved. A successful read-only
    # scan leaves every position and market unchanged. The header sum is
    # supplied by SumsExact on the incoming portfolio.
    sums = z.And(p.initial==z.Sum(cached),*(a==b for a,b in zip(margins,cached)))
    prove("Withdraw LeavesTheInitialMargin with SumsExact",z.And(domain,p.ok,sums),
          z.Sum(margins)<=p.after["portfolio",104,8]+p.after["portfolio",112,8])
    full = z.And(domain,*domains)
    success = z.And(p.ok,*oks)
    # Use the proved per-row equalities as lemmas on their common domain.
    prove("Withdraw same portfolio admission",z.And(full,*(a==b for a,b in zip(oks,allowed))),
          success==z.And(p.allowed,*allowed))
    prove("Withdraw empty portfolio",z.And(full,p.basic,p.initial==0,z.Not(z.Or(*active))),success)
    vault,received = z.Ints("wd_reserve wd_received")
    funding = z.And(words(vault,received),vault>=p.qty,received+p.qty<=MAX)
    committed = z.And(domain,p.ok,funding)
    prove("Withdraw payment and positions",committed,z.And(*p.effects.values()))
    fields = {"capital":("portfolio",104,8),"locked":("portfolio",112,8),
              "initial":("portfolio",128,8),"bankrupt":FLAG}
    before = {"balances."+k:p.before[loc] for k,loc in fields.items()}
    after = {"balances."+k:p.after[loc] for k,loc in fields.items()}
    before.update({"balances.key":p.meta["portfolio"]["key"], "authority.key":p.meta["owner"]["key"],
                   "request":p.ix[1,8],"balances.vault":vault,"balances.received":received})
    after.update({"balances.vault":vault-p.qty,"balances.received":received+p.qty})
    # The balance argument needs only the fixed guards. An unsuccessful
    # position scan can rule out a payment, but cannot change any balance.
    report = observations(project,"withdraw_margin",7,before,after,"authority",committed,
                          "Withdraw.YourFreeMoneyPays and stored initial margin")
    return dict(selector=7,source_sha256=digest,scope=__doc__,contracts=[report],
                slots=8,formal_equivalence=False)
