"""Local source cases of Never.OnlyMeTakesOutAndNamesAMatcher.

Use an arbitrary pre-existing portfolio whose owner did not sign. Assume
the loader's record, ownership, writable, signer and disjoint region
checks, the terminal close semantics, rollback, ordinary record liveness
and the runtime's isolation of data owned by Core. Token balances are SPL
data. The owner_program primitive permits just one external writer owned
by a non-token program other than Core. Outside steps may decrease vault
tokens but cannot edit Core portfolio data. No OnlyItSigns or VaultIsThere
premise is used. Reachability and compiled execution remain open.
"""
from hashlib import sha256
import json

import z3 as z
from rb import ir
from rb.language import Program
from rb.owner_call import binding

from backing_invariants import prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from current_records import Opening, PFLO
from rootbit_observations import observations
from source_close import Close
from source_credit import Credit, promises
from source_lookup import parse
from source_market import CheckedSource, fits

P = "portfolio"


def exceptional(project,source):
    c = Close(source,bounty=True)
    require(c.roles == [(P,("mut","owned"),904),("beneficiary",("mut",),0)] and
            c.debit==P and c.credit=="beneficiary" and c.public and not c.written,
            "unexpected public close")
    flags = [(P,136+96*i) for i in range(8)]
    require(set(c.bytes)==set(flags),"all eight places")
    occupied = z.Sum([z.If(c.bytes[k]==0,0,1) for k in flags])
    mark = sum(c.before[P,4+i,1]*256**i for i in range(4))
    fields = {"balances.bankrupt":mark,"balances.occupied":occupied,
              "balances.capital":c.before[P,104,8],"balances.locked":c.before[P,112,8],
              "balances.maintenance":c.before[P,120,8],"balances.initial":c.before[P,128,8]}
    domain = z.And(*c.domain,c.ix[0,1]==27,c.ok,
                   c.meta[P]["key"]!=c.meta["beneficiary"]["key"])
    prove("Never 3 public close only when Emptied",domain,z.And(
        mark==1,*(c.before[P,at,8]==0 for at in (104,112,120,128)),
        *(c.bytes[k]==0 for k in flags)))
    # The old header and occupied count are snapshot inputs. Only the
    # resulting size is observed on the terminal account.
    return observations(project,"unsigned_close",7,
        {**fields,"balances.key":c.meta[P]["key"],"balances.data_size":z.IntVal(904)},
        {**fields,"balances.data_size":z.IntVal(0)},None,domain,"Never 3 Emptied")


def excludes_watched(tag,source):
    """If this record were the one observed, the antecedent would fail."""
    if tag==5:
        p = Opening(source)
        prove("Never 3 opening requires blank marker",z.And(*p.domain,p.ok),
              p.before[P,0,4]!=PFLO)
        return
    if tag==7:
        p,_ = parse(source,current=True,withdraw_all=True)
        signer = "owner"
    elif tag==19:
        p = Close(source)
        signer = "beneficiary"
        require(p.debit==P and p.credit==signer and not p.public and not p.written,
                "owner close operands")
    else:
        require(tag==22,"unknown owner guard")
        p = CheckedSource(source)
        signer = "authority"
    require(any(name==signer and "signer" in flags for name,flags,_ in p.roles),
            "missing required signature")
    prove(f"Never 3 old owner must sign {tag}",z.And(*p.domain,p.ok),
          p.before[P,40,32]==p.meta[signer]["key"])


def matcher(source):
    # The lowered owner_program checks the context owner and excludes SPL
    # and Token-2022. Of the three forwarded accounts only context can change.
    p = Program(ir.encode_typed(source)[0])
    call, = [row[1] for _,row in p.body if row[0]=="invoke"]
    name,context,field = binding(*call.args[:2])
    require((name,context,field.value.id,field.attr)==("matcher_program","context","ask","matcher"),
            "unexpected matcher binding")


def check_deposit(source):
    # Even if the watched vault is the token *source* of a deposit, this
    # portfolio gains money or stays unchanged. Never 3 does not assume
    # that nobody else can sign for a vault.
    p = Credit(source)
    _,effects = promises(p,6,current=True)
    old = p.before["goal",104,8]
    new = p.after["goal",104,8]
    prove("Never 3 deposit cannot lower owedBy",z.And(*p.domain,p.ok,p.ix[0,1]==6),
          z.And(effects["frame"],new>=old,p.after["goal",112,8]==p.before["goal",112,8]))


def surviving(project,cases):
    # Overapproximate every potential write by an arbitrary new word.
    # In the only token-moving case that may also write this portfolio,
    # the independently checked deposit bound is enough.
    old,locked,capital,held = z.Ints("old_capital old_locked final_capital final_locked")
    exchange,holder,matcher_key,key = z.Ints("exchange holder matcher_key watched_portfolio")
    fell = z.Bool("vault_tokens_fell")
    alternatives = []
    for entry in cases.values():
        limits = []
        if not entry["can_move_tokens"]:
            limits.append(z.Not(fell))
        if entry["credit"]:
            limits.append(capital>=old)
        elif not entry["capital"]:
            limits.append(capital==old)
        if not entry["locked"]:
            limits.append(held==locked)
        alternatives.append(z.And(*limits))
    # Include an arbitrary outside, cleanup or rollback step with no change
    # to this live portfolio. No relation on vault tokens is necessary.
    alternatives.append(z.And(capital==old,held==locked))
    domain = z.And(words(old,locked,capital,held),*(fits(k,32) for k in (exchange,holder,matcher_key,key)),
                   z.Or(*alternatives))
    prove("Never 3 owedBy on unsigned portfolio when vault falls",z.And(domain,fell),
          old+locked<=capital+held)
    # These fields stay byte-for-byte identical by the frame check below.
    fixed = {"balances.marker":z.IntVal(PFLO),"balances.exchange":exchange,
             "balances.holder":holder,"balances.matcher":matcher_key}
    return observations(project,"unsigned_portfolio",4,
        {**fixed,"balances.key":key,"balances.capital":old,"balances.locked":locked,
         "vault_fell":z.If(fell,1,0),"new_capital":capital,"new_locked":held},
        {**fixed,"balances.capital":capital,"balances.locked":held},
        None,domain,"Never 3 unsigned portfolio")


def verify(project,history,signers):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,
            "wrong project")
    cases = {}
    for tag in TAGS:
        key = str(tag)
        frame = history["selectors"][key]
        # Use only the typed effect inventory from Never 1. Its vault
        # preconditions and monetary conclusions do not enter this proof.
        effects = signers["selectors"][key]
        row = rows[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and digest==row["source_sha256"]==build["bindings"][key]["source"]
                ==frame["source_sha256"]==effects["source_sha256"],"unbound operation "+key)
        source = raw.decode("ascii")
        spans = frame["portfolio_write_ranges"]
        require(all(0<=start<end<=904 for _,start,end in spans),"portfolio ranges")
        require((P in frame["closed"])==(tag in (19,27)),"portfolio close cases")
        if tag in (5,7,19,22):
            excludes_watched(tag,source)
            require(all(role==P for role,_,_ in spans),"unexpected second portfolio")
            spans = []
        if tag==27:
            close = exceptional(project,source)
        if tag==23:
            matcher(source)
        if tag==6:
            check_deposit(source)
        def overlaps(lo,hi):
            return any(start<hi and end>lo for _,start,end in spans)
        # OnlySums with the old bankruptcy word restored permits writes to
        # 4..8 and 104..136, plus any of the eight positions.
        require(not overlaps(0,4) and not overlaps(8,104),(tag,"portfolio identity write"))
        # The only external calls that could reduce an existing token
        # balance are the SPL transfers. InitDex requires a fresh vault.
        token = any(op.startswith("SPL ") for op in effects["primitives"])
        require(token==(tag in (6,7,8,9,21,24,25)),"unexpected token effect")
        cases[key] = dict(source_sha256=digest,can_move_tokens=token,credit=tag==6,
                          capital=overlaps(104,112),locked=overlaps(112,120))
    normal = surviving(project,cases)
    return dict(reference=UPSTREAM,compiler=CURRENT_COMPILER,elf_sha256=build["elf_sha256"],
                target="Never.OnlyMeTakesOutAndNamesAMatcher",scope=__doc__,selectors=cases,
                contracts=[normal,close],history_proved=False,formal_equivalence=False)
