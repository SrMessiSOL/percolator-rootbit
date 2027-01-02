"""Never 4 and 10 in the record model.

A DEX is tracked by its public key. A market or portfolio has one stored
DEX at the checked byte offset. The watch address can be reused. Use the
source constructors, lifetime write ranges, typed signer effects, declaration
checks and the position search. For 13 assume the exact consequence of Sane
that an active position names a market of that portfolio's DEX. For 4 take
OnlyItSigns for the other vault and the vault facts of current_signers.
Use the isolation, cleanup and nonempty DEX assumptions of current_lifetime.
No simulation of EntryStep or global derivation of Sane or VaultIsThere.
"""
from hashlib import sha256
import json

import z3 as z
from rb import ir
from rb.language import Program

from backing_invariants import prove, require, words
from current_core import TAGS, UPSTREAM
from current_records import Opening, PFLO
from current_price_history import required_before_writes
from rootbit_observations import observations
from source_market import fits
from source_search import Indexed, contract as search_contract

GROUPED = (10,11,12,15,23)
DEBITS = (7,9,21,25)


def role_key(program,role,field,at):
    info = {**program.accounts,**program.group}[role]
    require(info.fields[field] == (88+at,"pubkey"),("DEX field",role,field))


def same_group(program,tag,source):
    dex = "exchange" if tag in (10,12) else "dex"
    if tag in (10,12):
        fixed = ["portfolio"]
        group, field, error = "books","dex","127"
    else:
        fixed = ["loser","taker"] if tag==15 else ["bid","ask"]
        group = "takeover_books" if tag==15 else "trade_books"
        field,error = "exchange","32"
    for name in fixed:
        role_key(program,name,"exchange",8)
        require(required_before_writes(source,f"require {name}.exchange == {dex}.key else {error}"),
                ("missing portfolio check",tag,name))
    role_key(program,"market",field,16)
    # In the walks both visits repeat this check. In trades the first
    # pass covers the entire list before any fill. Group identity is stable.
    lines = [s.strip() for s in source.splitlines()]
    first = "look_j" if tag in (10,12) else "market_index"
    start = lines.index("for "+first+" in 0..len("+group+")")
    guard = f"require market.{field} == {dex}.key else 32"
    require(lines[start+(3 if tag in (10,12) else 2)]==guard and
            "break" not in lines and not any(s.startswith("market.") for s in lines[:start]),
            ("market group DEX guard",tag))
    return set(fixed+["market"])


def cleared(source):
    p = Indexed(source)
    assumptions = search_contract(p)
    # Only the 32-byte link of the active position comes from Sane.
    # The emitted code must itself compare all four key words.
    actual = sum(p.original[16+8*i]*2**(64*i) for i in range(4))
    watched = p.meta["market"]["key"]
    matches = p.before["portfolio",8,32]==p.before["market",16,32]
    accepted = z.And(assumptions["domain"],p.ok)
    prove("Never 4 selected active market",accepted,z.And(p.active!=0,actual==watched))
    sane = z.Implies(z.And(p.active!=0,actual==watched),matches)
    prove("Never 4 clearing stays in the DEX",z.And(accepted,sane),matches)


def provenance(tag,source,case,effects):
    writes = {name for kind in ("dex","market","portfolio")
              for name,_,_ in case[kind+"_write_ranges"]} | set(case["closed"])
    if tag in GROUPED:
        roles = same_group(Program(ir.encode_typed(source)[0]),tag,source)
        require(writes <= roles,("group writer",tag,writes))
    elif tag == 13:
        cleared(source)
        require(writes=={"portfolio","market"},"clear roles")
    elif tag == 17:
        p = Program(ir.encode_typed(source)[0])
        role_key(p,"portfolio","exchange",8)
        role_key(p,"resolution","exchange",16)
        require(writes=={"portfolio","resolution"} and required_before_writes(
            source,"require portfolio.exchange == resolution.exchange else 127"),"resolution roles")
    elif tag == 2:
        # current_create checks both the counter destination and the new
        # record's DEX key against the loaded DEX, including a blank marker.
        require(writes=={"market","dex"},"creation roles")
    else:
        require(len(writes)==1,("expected single writer",tag,writes))
    if tag in DEBITS:
        role = "portfolio" if tag == 7 else "market"
        p = Program(ir.encode_typed(source)[0])
        role_key(p,role,"exchange",8 if tag==7 else 16)
        role_key(p,"dex","vault_address",40)
        require(writes=={role} and
                required_before_writes(source,f"require {role}.exchange == dex.key else 127") and
                required_before_writes(source,"require dex.vault_address == vault.key else 113"),
                ("vault and debit DEX",tag))
    require(("SPL signed by vault PDA" in effects["primitives"])==(tag in DEBITS),
            ("unaccounted debit",tag))
    return sorted(writes)


def references(project):
    live,names,event,key = z.Ints("live names event tracked")
    def invariant(d,r):
        return z.And(0<=r,r<=d,d<=1)
    prove("Never 10 initial empty relation",z.BoolVal(True),invariant(0,0))
    step = z.And(invariant(live,names),fits(key,32),0<=event,event<=3,
                 z.Implies(event==1,live==0),z.Implies(event==2,z.And(live==1,names==0)),
                 z.Implies(event==3,names==1))
    after_d = z.If(event==1,1,live)
    after_r = z.If(event==2,1,z.If(event==3,0,names))
    prove("Never 10 additional step",step,invariant(after_d,after_r))
    return observations(project,"real_dex",2,
        {"event":event,"balances.key":key,"balances.dex_exists":live,"balances.names_dex":names},
        {"balances.dex_exists":after_d,"balances.names_dex":after_r},None,step,"Never 10 record links")


def apart(project,cases):
    # Choose the two addresses independently and an arbitrary byte of any
    # other record. The event can replace a byte only at a written address.
    # The group and fixed checks give a common DEX to all such addresses.
    a,b,writer,key = z.Ints("a b changed_group key")
    old,credit,out,replacement,prior = z.Ints("old credit out replacement old_byte")
    hit, observed = z.Bools("writes_other writes_first")
    tag = z.Int("operation")
    moving = z.Or(*(tag==op for op in DEBITS))
    # Deposit-from-vault is ruled out by Never 1. Outgoing transfer CPIs
    # debit only the vault named at offset 40 in their own DEX. Credits to
    # the observed other vault are allowed from any operation.
    debit = z.If(z.And(moving,writer==b),out,0)
    new = old-debit+credit
    datum = z.If(hit,replacement,prior)
    domain = z.And(fits(a,32),fits(b,32),fits(key,32),a!=b,
                   z.Or(*(tag==int(k) for k in cases)),observed,
                   z.Implies(observed,writer==a),z.Implies(hit,writer==b),
                   fits(prior,1),fits(replacement,1),words(old,new,out,credit))
    prove("Never 4 arbitrary other byte and vault",domain,z.And(datum==prior,new>=old))
    return observations(project,"dex_isolation",2,
        {"changed":a,"writer":writer,"incoming":credit,"debit":out,"replacement":replacement,
         "balances.key":key,"balances.exchange":b,"balances.datum":prior,"balances.vault":old},
        {"balances.exchange":b,"balances.datum":datum,"balances.vault":new},None,domain,
        "Never 4 other DEX")


def verify(project,history,signers):
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    output = {}
    for tag in TAGS:
        key = str(tag)
        frame = history["selectors"][key]
        effect = signers["selectors"][key]
        raw = (project/rows[key]["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(digest == effect["source_sha256"] == frame["source_sha256"],"DEX source "+key)
        src = raw.decode("ascii")
        if tag == 5:
            p = Opening(src)
            prove("Never 10 new portfolio names its DEX",z.And(*p.domain,p.ok),z.And(
                p.before["dex",0,4]==int.from_bytes(b"PDEX","little"),
                p.before["portfolio",0,4]==0,p.after["portfolio",0,4]==PFLO,
                p.after["portfolio",8,32]==p.meta["dex"]["key"]))
        output[key] = dict(source_sha256=digest,writers=provenance(tag,src,frame,effect))
    return dict(reference=UPSTREAM,scope=__doc__,selectors=output,
                targets=["Never.DexesAreApart","Never.EveryRecordNamesARealDex"],
                contracts=[references(project),apart(project,output)],history_proved=False,formal_equivalence=False)
