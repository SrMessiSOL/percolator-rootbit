"""Untouched and PaysOnlyItsOwn on the loaded record model.

Assume the role and disjointness checks, successful ordered visits, Sane
rows, the position key/member correspondence, the settlement cuts, and
the SPL, signer and CPI premises of current_consent and current_vault.
A trade on two previously absent rows begins with no basis, locks or
gains and therefore no signed price result. The witness excludes the
owner and, for 23, requires the watched matcher field to be zero.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_consent import excludes_watched
from current_core import TAGS
from current_trading import block, chunk, common, observe
from source_credit import Credit, promises
from source_offer import shape
from source_payout import Payout, POTS, specification
from source_walk import decision, parse


ZERO = z.IntVal(0)


def untouched(project,sources):
    for tag in (5,7,19,22):
        excludes_watched(tag,sources[tag])
    # An arbitrary word of an arbitrary row of a surviving portfolio.
    # The empty position list of an erased portfolio is modeled by zeros.
    word = z.Int("watched_word")
    c = Credit(sources[6])
    _,effects = promises(c,6,current=True)
    old = c.before["goal",104,8]
    locked = c.before["goal",112,8]
    post = c.after["goal",104,8]
    ok = z.And(*c.domain,c.ok,c.ix[0,1]==6,words(word))
    prove("Untouched credit",ok,z.And(effects["frame"],post>=old,
          c.after["goal",112,8]==locked))
    reports = [observe(project,"untouched",3,dict(deposit=post-old),
               dict(capital=old,locked=locked,row_word=word),
               dict(capital=post,locked=c.after["goal",112,8],row_word=word),ok,
               "Untouched credit")]
    # A successful walk must supply the key of each active row. Thus
    # disjoint market keys force an empty visit list. From the real
    # guards, 12 can then succeed only when the capital was already zero.
    for tag in (10,12):
        guards,_ = parse(sources[tag],tag,count_closes=tag==12)
        bounds,accept,_,cash,debt = decision(tag,guards,count_closes=tag==12)
        empty = z.And(bounds,accept,debt==0)
        dest = cash-debt if tag==10 else ZERO
        prove("Untouched empty walk "+str(tag),empty,dest==cash)
        reports.append(observe(project,"untouched",3,dict(deposit=ZERO),
                       dict(capital=cash,locked=ZERO,row_word=ZERO),
                       dict(capital=dest,locked=ZERO,row_word=ZERO),empty,
                       "Untouched walk "+str(tag)))
    for tag,role in ((13,"market"),(17,"resolution")):
        require(f"require key_matches(portfolio, base + 16, {role}) == 1 else 110"
                in sources[tag],"mandatory selected market "+str(tag))
    for tag in (11,15,23):
        shape(tag,sources[tag])
        for role,signer in {11:[("bid","buyer"),("ask","seller")],
                            15:[("taker","owner")],23:[("bid","buyer")]}[tag]:
            require(f"require {role}.holder == {signer}.key else 51" in sources[tag] and
                    f"account {signer} signer" in sources[tag],"required owner "+role)
    require("require is_zero(ask, 72, 32) == 0 else 35" in sources[23],"matcher consent")
    # As current_frames checks, 15 has exactly one nonempty request.
    # A missing loser leg has both lock and MM zero, failing the guard.
    lines = [s.strip() for s in sources[15].splitlines()]
    body = [re.sub(r" else \d+$"," else 34",s.replace("step_fn2_calc","calc"))
            for s in lines[984:1046]]
    a,b,c,d = z.Ints("capital locked mm gains")
    gate = block(body,dict(st_capL=a,st_lockL=b,step_read_41=ZERO,step_read_39=ZERO,
                           st_mmL=c,st_gains=d,step_read_38=ZERO))
    prove("15 cannot take from a missing position",words(a,b,c,d),z.Not(gate.ok))
    # 27 has no positions or capital left. The complete close guards
    # are checked independently by current_consent.exceptional.
    require("require portfolio.capital == 0 else 119" in sources[27] and
            "require portfolio.locked == 0 else 119" in sources[27] and
            "require load8(portfolio, 136 + i * 96) == 0 else 119" in sources[27],
            "public empty close")
    return reports


def payment(project,source,tag):
    p = Payout(source)
    bounds,allowed,effects,_,amount = specification(p,tag,full_buffer_if_uncleared=tag==25)
    key,pot = POTS[tag]
    ok = z.And(bounds,p.ok)
    old,new = (state["market",pot,8] for state in (p.before,p.after))
    signed = z.And(p.signed,p.meta["authority"]["key"]==p.before["market",key,32])
    prove("PaysOnlyItsOwn "+str(tag),ok,z.And(allowed,effects["frame"],signed,new+amount==old))
    return observe(project,"market_outflow",1,dict(debit=amount,authorized=z.If(signed,1,0),
                   involved=ZERO),dict(amount=old),dict(amount=new),ok,"Market authority "+str(tag))


def empty_trade(project,source,tag):
    lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
    shared = common(tag,lines)
    cash,pool,lent,funds,owed,live = z.Ints("cash pool lent funds owed live")
    # Zero raw at this market makes both index products zero. The two
    # absent rows have no prior claim. Read the emitted booking outputs.
    gain,held = (("step_read_28","step_read_35"),("step_read_31","step_read_38")) if tag==11 else (
                   (52,59),(55,62))
    claims = []
    total = owed
    for i,delta in enumerate((0,52)):
        book = block(chunk(shared,103+delta,50)+chunk(shared,121+delta,18),
                     {("step_read_8" if i==0 else 114):total,gain[i]:ZERO,held[i]:ZERO,
                      85+delta:ZERO,101+delta:ZERO})
        total = book[114+delta]
        claims.append(book[122+delta])
        prove("No opening claim "+str((tag,i)),words(owed),z.And(
              book.ok,total==owed,claims[-1]==0,book[121+delta]==0,book[123+delta]==0))
    both = shared.index(f"require calc122 <= {MAX} - calc174 else 34")
    pay = block(shared[both:both+2]+chunk(shared,195,80),
                {122:claims[0],174:claims[1],121:ZERO,173:ZERO,166:owed,194:funds,
                 4:live,180:pool,178:cash,181:lent})
    dom = z.And(words(cash,pool,lent,funds,owed,live),live<=1,pay.ok)
    prove("No collection from uninvolved market "+str(tag),dom,
          z.And(pay[198]==0,pay[205]==pool,pay[202]==cash))
    return observe(project,"market_outflow",1,dict(debit=pay[198],authorized=ZERO,
                   involved=ZERO),dict(amount=pool),dict(amount=pay[205]),dom,
                   "No market debit on two absent rows "+str(tag))


def verify(project,history):
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    refs,sources = {},{}
    for tag in TAGS:
        k = str(tag)
        row = history["selectors"][k]
        body = (project/inventory[k]["output"]).read_bytes()
        digest = sha256(body).hexdigest()
        require(inventory[k]["generated"] and inventory[k]["source_sha256"]
                ==row["source_sha256"]==digest,"isolation binding "+k)
        refs[k] = digest
        sources[tag] = body.decode("ascii")
        if tag not in (5,6,7,10,11,12,13,15,17,19,22,23,27):
            require(not row["portfolio_write_ranges"] and "portfolio" not in row["closed"],
                    "unclassified portfolio "+k)
        if tag not in (2,8,9,10,11,12,15,16,17,21,23,24,25,26):
            require(all(lo>=408 or hi<=360 for _,lo,hi in row["market_write_ranges"]),
                    "unclassified pot "+k)
    reports = untouched(project,sources)
    reports.extend(payment(project,sources[tag],tag) for tag in (9,21,25))
    reports.extend(empty_trade(project,sources[tag],tag) for tag in (11,23))
    return dict(scope=__doc__,contracts=reports,targets=["Headline.Untouched","Headline.PaysOnlyItsOwn"],
                source_sha256=refs,formal_equivalence=False,
                premises=["The other record and pot cases use current_vault, current_internal and current_consent",
                          "Only a matched market can be visited by a walk, clear or claim",
                          "Clearing and a triggered takeover require a pre-existing position",
                          "A continuing market excludes creation. Closed markets have zero pots"])
