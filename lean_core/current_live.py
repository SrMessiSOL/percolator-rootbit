"""Last clause of Sane on a watched DEX, market or portfolio account.

Track presence by the typed record predicate, independent of its SOL
balance. Check the three constructors, close debits, credit to an
arbitrary recipient (including a surviving Core record), and frames at
every other writer. The only System debit on 0 requires an empty payer.
Assume disjoint roles, successful primitive semantics, classic nonnative
SPL, a matcher limited to its context, and the runtime rules for outside
steps and zero-balance cleanup. This is the lamport clause only.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from current_records import Opening
from current_signers import footprint
from current_trading import observe
from source_close import Close
from source_init import Creation
from source_market import CheckedSource, specification

Z = z.IntVal(0)
ONE = z.IntVal(1)


def apply(project,label,domain,live,old,add,create,erase,active,amount):
    prove(label,domain,z.And(words(amount),z.Implies(active!=0,amount>0),
          z.Implies(amount==0,active==0)))
    return observe(project,"live_lamports",2,
        dict(opened=create,removed=erase,received=add),
        dict(live=live,sol=old),dict(live=active,sol=amount),domain,label)


def constructor(project,tag,source):
    if tag==0:
        p = Creation(source)
        ok = z.And(*p.domain,p.ok)
        # A stored market, portfolio or DEX cannot pay for the PDA.
        payer = p.meta["payer"]
        prove("Sane 0 payer",ok,z.And(
              z.Implies(p.debit>0,payer["size"]==0),
              z.Implies(payer["size"]!=0,p.cash==payer["lamports"]),
              p.meta["vault"]["size"]==0))
        role = "dex"
    elif tag==2:
        p = CheckedSource(source)
        _,_,frame,_,square,product = specification(p)
        require(frame,"constructor frame")
        ok = z.And(*p.domain,z.substitute(p.ok,(square,z.Int("square_cut")),
                                          (product,z.Int("product_cut"))))
        role = "market"
    else:
        p = Opening(source)
        ok = z.And(*p.domain,p.ok)
        role = "portfolio"
    rent = p.meta[role]["lamports"]
    return apply(project,"Sane opening "+role,ok,Z,rent,Z,ONE,Z,ONE,rent)


def closed(project,tag,source):
    p = Close(source,bounty=tag==27)
    src,dst = p.meta[p.debit],p.meta[p.credit]
    live = z.Int("recipient_is_record")
    rent,old = src["lamports"],dst["lamports"]
    ok = z.And(*p.domain,p.ok,src["key"]!=dst["key"],
               0<=live,live<=1,live<=old)
    return [apply(project,"Sane removal "+str(tag),ok,ONE,rent,Z,Z,ONE,Z,Z),
            apply(project,"Sane recipient "+str(tag),ok,live,old,rent,Z,Z,live,p.credit_after)]


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,
            "lamport build")
    digests,specs,frames = {},[],{}
    for tag in TAGS:
        key = str(tag)
        item = history["selectors"][key]
        raw = (project/rows[key]["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(rows[key]["generated"] and digest==build["bindings"][key]["source"]==
                rows[key]["source_sha256"]==item["source_sha256"],"unbound lamports "+key)
        digests[key] = digest
        source = raw.decode("ascii")
        # No store outside the record data regions, except these primitives.
        effects = footprint(tag,source)["primitives"]
        frames[key] = effects
        for name,creates in (("dex",0),("market",2),("portfolio",5)):
            require(any(a<4 and b>0 for _,a,b in item[name+"_write_ranges"])==(tag==creates),
                    "record marker "+name+key)
        if tag in (0,2,5):
            require(effects==(["initialize token account"] if tag==0 else []),"create frame")
            specs.append(constructor(project,tag,source))
        elif tag in (19,26,27):
            require(effects==["close Core record, credit lamports"],"close frame")
            specs.extend(closed(project,tag,source))
        else:
            require(all(e in ("SPL signed by payer","SPL signed by vault PDA",
                    "matcher without a forwarded signer") for e in effects),"metadata effect")
    # For all nondebits: data-only instructions, token effects, matcher
    # and clock preserve the SOL field. Independent credits can only add.
    old,add,live = z.Ints("prior credited live")
    frame = z.And(words(old,add),old+add<=MAX,0<=live,live<=1,live<=old)
    specs.append(apply(project,"Sane unchanged or credited",frame,live,old,add,Z,Z,live,old+add))
    return dict(targets=["Headline.KeepsSane","Headline.StaysSane"],scope=__doc__,
        contracts=specs,source_sha256=digests,primitives=frames,formal_equivalence=False)
