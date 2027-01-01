"""Never 1 for the generated Core operations, one step at a time.

Assume the loader's role, layout, isolation and signer checks, a live
self-authorized SPL vault without a delegate as in Headline.VaultIsThere,
distinct live DEX vaults, OnlyItSigns, working PDA and classic SPL semantics.
A failed transaction rolls back. Time, cleanup and outside programs cannot
debit this non-native vault. The matcher receives no vault signing power.
These are local obligations. The argument does not prove the assumptions
for all reached states, model the full EntryStep relation or prove lowering.
"""
import ast
from hashlib import sha256
import json

import z3 as z
from rb import ir
from rb.language import Program, address, expression

from backing_invariants import prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from current_price_history import required_before_writes, target_region
from rootbit_observations import observations
from source_credit import Credit, TARGET, promises as pay_in
from source_init import Creation, promises as init
from source_lookup import parse
from source_market import fits
from source_payout import POTS, SPL, Payout, specification

DEBITS = {7,9,21,25}


def footprint(tag, source):
    """Account for every effect in the typed operation, including grouped stores."""
    program = Program(ir.encode_typed(source)[0])
    require(program.checked_integers, "expected checked operation")
    roles = {**program.accounts, **program.group}
    external, writes = [], set()
    for line,row in program.body:
        op = row[0]
        if op in ("let","var","require","if","else","end","for","done","break","accept",
                  "__rbi_lookup","__rbi_endlookup","__rbi_log64","__rbi_call","validate_pda"):
            continue
        if op in ("invoke","close","create_pda"):
            require(len(row)==2 and isinstance(row[1],ast.Call), "invalid primitive")
            args = row[1].args
            if op == "close":
                require(tag in (19,26,27) and len(args)==3 and isinstance(args[0],ast.Name)
                        and "owned" in roles[args[0].id].flags, "unexpected close")
                external.append("close Core record, credit lamports")
            elif op == "create_pda":
                require(tag == 0 and [ast.unparse(x) for x in args] ==
                        ["payer","vault","system","classic","mint","vault"], "unexpected new PDA")
                external.append("initialize token account")
            elif tag == 23:
                require(len(args)==3 and ast.unparse(args[0]) ==
                        "owner_program(matcher_program, context, ask.matcher)" and
                        ast.unparse(args[1]) == "[write(context), read(ask), read(instructions)]",
                        "unexpected matcher rights")
                external.append("matcher without a forwarded signer")
            else:
                require(len(args)==3 and ast.unparse(args[0])=="spl" and
                        roles["spl"].target==address(SPL) and isinstance(args[1],ast.List),
                        "unexpected payment program")
                metas = args[1].elts
                require(len(metas)==4, "unexpected transfer roles")
                if tag in TARGET:
                    require([ast.unparse(x) for x in metas] ==
                            ["write(source)","read(mint)","write(vault)","sign(payer)"], "deposit roles")
                    external.append("SPL signed by payer")
                else:
                    require(tag in DEBITS and [ast.unparse(x) for x in metas[:3]] ==
                            ["write(vault)","read(mint)","write(destination)"] and
                            ast.unparse(metas[3]).startswith("sign_with(vault, "),
                            "unexpected signing path")
                    external.append("SPL signed by vault PDA")
            continue
        if op == "__rbi_zero_tail":
            require(tag==5 and row[1]=="portfolio", "unexpected zero_tail")
            role = roles[row[1]]
            span = role,role.minimum,None
        else:
            require("=" in row,(tag,line,op))
            span = target_region(expression(row[:row.index("=")]),roles)
        if span is None:
            continue
        role,start,end = span
        require("owned" in role.flags and "mut" in role.flags, (tag,line,"direct write outside Core",role.name))
        if "prefix" in role.flags:
            require(required_before_writes(source,"require data_len("+role.name+") == 904 else 32"),
                    "unresolved portfolio size")
        else:
            require(role.size in (80,472,904) and end is not None and end<=role.size,
                    (tag,line,"unexpected write region"))
            # The identity of an existing vault may not be redirected.
            if role.size==80 and start<72 and end>40:
                require(tag==0 and role.name=="dex", "existing vault address overwritten")
        writes.add(role.name)
    expected = tag in DEBITS or tag in TARGET or tag in (0,19,23,26,27)
    require(len(external)==int(expected),(tag,external))
    return dict(direct_data_writes=sorted(writes), primitives=external)


def fresh_vault(source):
    p = Creation(source)
    allowed, effects = init(p)
    v = p.meta["vault"]
    # The previous vault, if any, has a 165-byte token record. Creation
    # instead requires an empty system account, independent of its rent.
    prove("Never 1 only a fresh vault may be initialized", z.And(*p.domain,p.ok),
          z.And(allowed, effects["CreationRequest"], effects["ExactlyThisDex"],
                effects["ConditionalEmptyVault"], v["size"]==0, v["owner"]==0))


def deposit(source, tag):
    p = Credit(source)
    allowed,effects = pay_in(p,tag,current=True)
    accepted = z.And(*p.domain,p.ok,p.ix[0,1]==tag)
    prove(f"Never 1 deposit {tag} operands",accepted,z.And(allowed,effects["PaysIn"]))
    # The watched vault may belong to another DEX. A payer may be an SPL
    # delegate generally, but a live Core vault has no delegate. No outer
    # signer is this vault under OnlyItSigns.
    watch, owner, delegate, opt, old = z.Ints("watched owner delegate option tokens_old")
    src,dst,payer = (p.meta[k]["key"] for k in ("source","vault","payer"))
    successful = z.And(accepted,fits(watch,32),words(old),payer!=watch,
                       z.Implies(src==watch,z.And(owner==watch,opt==0)),
                       z.Or(owner==payer,z.And(opt==1,delegate==payer)))
    amount = p.payload[1]
    new = old + z.If(dst==watch,amount,0) - z.If(src==watch,amount,0)
    prove(f"Never 1 deposit {tag} cannot spend another vault",successful,
          z.And(src!=watch,new>=old))


def outgoing(project,source,tag):
    if tag == 7:
        # The scan is read only. Dropping its refusal conditions generalizes
        # the successful-call obligation to every typed withdrawal prefix.
        p,_ = parse(source,current=True,withdraw_all=True)
        domain,allowed,effects,qty = z.And(*p.domain),p.allowed,p.effects,p.qty
        role,auth,at,key_at = "portfolio","owner",104,40
    else:
        p = Payout(source)
        domain,allowed,effects,_,_ = specification(p,tag,full_buffer_if_uncleared=tag==25)
        role,auth,qty = "market","authority",p.payload[1]
        key_at,at = POTS[tag]
    label = f"Never 1 debit {tag}"
    success = z.And(domain,p.ok)
    authority = p.meta[auth]["key"]
    controller = p.before[role,key_at,32]
    signed = z.And(p.signed,controller==authority)
    src,dst,dex = (p.meta[k]["key"] for k in ("vault","destination","dex"))
    prove(label+" original signer and exact request",success,
          z.And(allowed,*effects.values(),signed,p.before["dex",40,32]==src,
                z.Not(z.substitute(p.ok,(p.signed,z.BoolVal(False))))))
    before,after = p.before[role,at,8],p.after[role,at,8]
    if tag == 7:
        locked,new_locked = p.before[role,112,8],p.after[role,112,8]
        loss = before+locked-after-new_locked
        away = z.If(z.And(signed,loss>0),loss,0)
    else:
        locked = new_locked = z.IntVal(0)
        # The selected authority must have signed. Allow every subset of
        # other authorities, even when two of them name the same key.
        terms = []
        for _,pot_at in POTS.values():
            loss = p.before[role,pot_at,8] - p.after[role,pot_at,8]
            present = signed if pot_at==at else z.Bool("extra_signer_"+str(pot_at))
            terms.append(z.If(z.And(present,loss>0),loss,0))
        away = z.Sum(terms)
    prove(label+" signedAway",success,z.And(qty>=0,away==qty))
    # A source token account of another DEX cannot cause a decline here.
    # At most one outgoing SPL transfer exists in this operation.
    vault, exchange, old, rest = z.Ints("watch_vault watch_dex tokens_before other_signed_away")
    new = old + z.If(dst==vault,qty,0) - z.If(src==vault,qty,0)
    funded = z.And(success,fits(vault,32),fits(exchange,32),words(old,new),rest>=0,
                   (src==vault)==(dex==exchange))
    # eraseDups retains the touched record exactly once because it occurs
    # among the fixed metas. All remaining contributions are naturals.
    total = rest + z.If(dex==exchange,away,0)
    falls = z.And(funded,new<old)
    prove(label+" vault decline bound",falls,
          z.And(dex==exchange,src==vault,qty>0,signed,old-new<=total))
    prove(label+" foreign payment",z.And(funded,dex!=exchange),new>=old)
    if tag==7:
        prove(label+" ALL on zero free capital",z.And(funded,dex==exchange,qty==0),new==old)
    return observations(project,"vault_signers",6,
        {"paid":qty,"balances.controller":controller,"balances.held":before,
         "balances.locked":locked,"balances.vault":old,"balances.key":p.meta[role]["key"],
         "authority.key":authority},
        {"balances.controller":p.after[role,key_at,32],"balances.held":after,
         "balances.locked":new_locked,"balances.vault":new},"authority",falls,label)


def verify(project):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER and
            build["generated"]==TAGS and not build["manual"], "wrong project")
    results = {}
    for tag in TAGS:
        key = str(tag)
        row = rows[key]
        path = project/row["output"]
        require(path.parent==project and row["generated"], "missing generated operation")
        raw = path.read_bytes()
        digest = sha256(raw).hexdigest()
        require(digest==row["source_sha256"]==build["bindings"][key]["source"], "unbound source "+key)
        source = raw.decode("ascii")
        item = dict(source_sha256=digest,**footprint(tag,source))
        if tag==0:
            fresh_vault(source)
        elif tag in TARGET:
            deposit(source,tag)
        elif tag in DEBITS:
            item["contract"] = outgoing(project,source,tag)
        results[key] = item
    print("Never.VaultFallsOnlyForSigners local cases",len(results),"selectors")
    return dict(reference=UPSTREAM,compiler=CURRENT_COMPILER,elf_sha256=build["elf_sha256"],
                target="Never.VaultFallsOnlyForSigners",scope=__doc__,selectors=results,
                history_proved=False,formal_equivalence=False)
