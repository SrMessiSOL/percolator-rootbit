"""Inductive position and market references on generated Core source.

Quantify over an arbitrary DEX, portfolio and pair of physical slots.
Preserve nonempty, valid rows and referential integrity at the same
writes as the source counter, margin and lamport proofs. The four
heldIn columns share the same participant mask. A resolved market
admits flat claims only. Removal cannot strand even an unpaid flat row.

The proof boundary is decoded account steps with the source lookup,
store, arithmetic, CPI and external frame semantics of the cited reports.
The result does not prove loading of arbitrary bytes or the compiler.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from current_no_rug import relation
from current_trading import observe
from source_market import fits

Z = z.IntVal(0)
CAP = 2**57


def bit(b):
    return z.If(b,1,0)


def certify(project,label,domain,number,status,other,active,mid,side,units,gain,mm,im,lock):
    # A transient active flat row with zero pnl must be cleared in
    # finish. The final row is a noPosition or a valid market reference.
    empty = z.And(active==0,mid==0,side==0,units==0,gain==0,mm==0,im==0,lock==0)
    live = z.And(active==1,mid==number,mid>0,mid!=other,
                 z.Or(side!=0,gain>0),side>=0,side<=2,(side==0)==(units==0),
                 z.Implies(side!=0,status!=2),
                 z.Implies(side==0,z.And(mm==0,im==0,lock==0)))
    prove(label+" complete after row",domain,z.And(
          words(mid,side,units,gain,mm,im,lock),mm<=CAP,im<=CAP,z.Or(live,empty)))
    return observe(project,"reached_position",6,
        dict(market_id=number,status=status,other_id=other,
             long_units=z.If(side==1,units,0),short_units=z.If(side==2,units,0),
             pnl=gain,maintenance=mm,initial=im,retained=lock),{},
        dict(active=active,number=mid,side=side,basis=units,gain=gain,mm=mm,im=im,locked=lock),
        domain,label)


def trade(project,refs,tag):
    a,b,pack = relation(project,"count_trade_leg",refs)
    h,j,place = relation(project,"sane_slot",refs)
    m,n,rate = relation(project,"cached_margins",refs)
    _,market,allowed = relation(project,"offer_call_atmark" if tag==15 else "offer_call_price",refs)
    side,basis = b["side"],b["basis"]
    gain,lock = z.Ints("post_gain post_lock")
    # current_flat checks these three equalities at the source writes.
    # Use the exact wipe predicate checked in current_count_trade.finish.
    flat = z.Implies(side==0,z.And(n["mm"]==0,n["im"]==0,lock==0))
    wipe = z.And(lock==0,basis==0,gain==0)
    active = z.Not(wipe)
    domain = z.And(pack,place,rate,allowed,words(lock,gain),
                   m["units"]==basis,flat,h["erased"]==bit(wipe))
    return certify(project,"Sane traded row "+str(tag),domain,
        h["market_id"],market["status"],h["other_id"],j["used"],j["number"],
        z.If(active,side,0),z.If(active,basis,0),gain,n["mm"],n["im"],lock)


def walk(project,refs,tag):
    a,b,write = relation(project,"walk_call_row",refs)
    side,u = a["side"],a["units"]
    mid,status,other,next_status = z.Ints("market status other post_status")
    # Header and key words are preserved unless the 12-word wipe runs.
    # Take the 0 -> 1 change only on liquidation, as in transition(12).
    dom = z.And(write,words(mid,other),mid>0,mid!=other,fits(status,1),
          z.Or(next_status==status,z.And(z.BoolVal(tag==12),status==0,next_status==1)),
          side<=2,(side==0)==(u==0),z.Implies(side!=0,status!=2),
          a["gone"]<=int(tag==12),b["mm"]<=CAP,b["im"]<=CAP,
          z.Implies(side==0,z.And(a["balances.lock"]==0,b["mm"]==0,b["im"]==0)))
    active = b["cleared"]==0
    return certify(project,"Sane walked row "+str(tag),dom,mid,next_status,other,
                   bit(active),z.If(active,mid,0),z.If(active,side,0),z.If(active,u,0),
                   b["unpaid"],b["mm"],b["im"],b["lock"])


def retired(project,sources):
    from current_release import clear_state, claim_state
    p,c,_,_ = clear_state(sources[13])
    domain = z.And(c["domain"],p.ok)
    # The successful clear also keeps the key, including its high bytes.
    # The side byte is removed without canonicalising the active byte.
    f = p.original
    row = p.row
    mid,other = f[8],z.Int("other_number")
    dom = z.And(domain,words(mid,other),mid>0,other!=mid)
    live = row[0]%256!=0
    prove("Sane 13 all physical fields",dom,z.And(
          z.Implies(live,z.And(*(row[k]==f[k] for k in (8,16,24,32,40)),row[64]>0)),
          z.Implies(z.Not(live),z.And(*(v==0 for v in row.values())))))
    # Cut the concrete low-byte extraction out of the Rootbit path
    # disjunction. Discharge that cut on the actual post-write words.
    status,gain = c["status"],f[64]
    prove("Sane 13 flat or erased interface",dom,z.And(
        live==(gain>0),row[8]==z.If(gain>0,mid,0),row[0]/256%256==0,
        row[48]==0,row[64]==gain,row[72]==0,row[80]==0,row[88]==0,
        fits(status,1),words(gain)))
    bound = z.And(words(mid,other,gain),mid>0,other!=mid,fits(status,1))
    clear = certify(project,"Sane cleared row",bound,mid,status,other,
                    bit(gain>0),z.If(gain>0,mid,0),Z,Z,gain,Z,Z,Z)
    p,read,_,_,_ = claim_state(sources[17])
    domain = z.And(*p.domain,read(p.ok))
    require(set(dict(p.clear))==set(range(0,96,8)),"claim row size")
    prove("Sane 17 noPosition",domain,z.And(*(read(v)==0 for _,v in p.clear)))
    return clear


def references():
    # For a nonselected occupied position the only danger is a change
    # of market identity or resolution. Sane heldIn on a singleton is
    # enough here. Do not require exact global counts in KeepsSane.
    s,gain,total,n,status,mid,tag = z.Ints("side pnl total legs status number op")
    mark,watch,dex,home = z.Ints("market watched dex home")
    active = s!=0
    hit = watch==mark
    entry = z.And(words(s,gain,total,n,mid),mid>0,s<=2,fits(status,1),
        z.Or(active,gain>0),z.Implies(active,status!=2),gain<=total,bit(active)<=n,
        *(fits(k,32) for k in (mark,watch,dex,home)),home==dex)
    valid = z.And(entry,z.Or(*(tag==i for i in TAGS)),
        z.Implies(z.And(hit,tag==26),z.And(n==0,total==0)),
        z.Implies(z.And(hit,tag==16),n==0),
        z.Implies(tag==2,z.Not(hit)))
    next_status = z.If(z.And(hit,tag==16),2,
                       z.If(z.And(hit,z.Or(tag==12,tag==14),status==0),1,status))
    prove("Sane surviving key names a live compatible market",valid,z.And(
          z.Not(z.And(hit,tag==26)),z.Implies(active,next_status!=2)))
    prove("Sane a flat claim survives resolution",
          z.And(valid,tag==16,hit),z.And(s==0,gain>0,next_status==2))
    # Per-slot erasure is the only way to make an old slot inactive.
    # Creation clears the suffix of the header and all 8 * 96 bytes.
    j,k,byte = z.Ints("slot sibling byte_offset")
    prove("Sane noPosition and sibling frame",z.And(0<=j,j<8,0<=k,k<8,k!=j,
          0<=byte,byte<96),z.And(136+96*j+byte<904,
          z.Or(136+96*j+byte<136+96*k,136+96*j+byte>=136+96*(k+1))))



def cons():
    # Induct on the chosen Nodup list. Partition it with one and the
    # same membership decision for all columns. Put unselected writers
    # back before using the incoming Sane or VaultCovers on that union.
    hit = z.Bool("in_written_set")
    clauses, facts = [], []
    for i in range(5):
        same,u,v,old,new,a,b,x,y = z.Ints(" ".join(
            s+str(i) for s in "same old new prior after removed added before_sum after_sum".split()))
        r = z.If(hit,0,u)
        clauses.extend([same>=0,u>=0,v>=0,a>=0,b>=0,
                        z.Implies(z.Not(hit),u==v),x==same+a,y==same+b,
                        old==x+u,new==y+v])
        facts.extend([old==same+r+a+z.If(hit,u,0),
                      new==same+r+b+z.If(hit,v,0)])
    prove("Reached distinct list common key partition",z.And(*clauses),z.And(*facts))
    # Subset sum is bounded by the sum of all writers. Split the
    # remaining writer list by inclusion. No cardinality bound is used.
    chosen,total,head = z.Ints("chosen total head")
    prove("Reached writer subset nil",z.And(chosen==0,total==0),chosen<=total)
    prove("Reached writer subset cons",z.And(chosen>=0,chosen<=total,head>=0),
          chosen+z.If(hit,head,0)<=total+head)


def subset(project,label,domain,old,new,a,b,selected,untouched):
    # The common-key partition gives the contribution 'untouched'.
    # Use the pre-state invariant with all distinct writers included.
    d = z.And(domain,untouched>=0,untouched+a<=old)
    prove(label+" all writer and subset bounds",d,z.And(words(old,new,a,b,selected,untouched),
          old-a<=new-b,selected<=b,untouched+selected<=new,
          z.Implies(z.And(untouched+a==old,selected==b,old-a==new-b),untouched+selected==new)))
    return observe(project,"reached_subset",3,
        dict(untouched=untouched,touched=b,included=selected,next_limit=new),
        dict(limit=old,part=a),dict(limit=new,part=b,selected=untouched+selected),d,label)


def holdings(project,refs):
    # On a two-role write take both raw, count and gain deltas from
    # their native contracts. Both role choices are shared by all four
    # columns, including the case where neither role was requested.
    t,u,counts = relation(project,"count_trade",refs)
    p,q,gains = relation(project,"sane_holdings",refs)
    x,y = z.Bools("pick_a pick_b")
    specs = []
    for field in ("long","short","count","pnl"):
        if field=="pnl":
            old,new,a,b = p["balances.total"],q["total"],p["balances.part"],q["part"]
        else:
            m,k = "market_"+field,"pair_"+field
            old,new,a,b = t["balances."+m],u[m],t["balances."+k],u[k]
        one,two,rest = z.Ints("first_"+field+" second_"+field+" rest_"+field)
        domain = z.And(counts,gains,words(one,two),one+two==b)
        specs.append(subset(project,"Sane pair "+field,domain,old,new,a,b,
                            z.If(x,one,0)+z.If(y,two,0),rest))
    # A one-row write can erase the direction and leave a flat claim.
    i,j,visit = relation(project,"count_market",refs)
    for field,side in (("long_raw",1),("short_raw",2),("legs",0)):
        def amount(s,n):
            return z.If(s==side,n,0) if side else bit(s!=0)
        a = amount(i["balances.side"],i["balances.units"])
        b = amount(j["side"],j["units"])
        specs.append(subset(project,"Sane single "+field,visit,i["balances."+field],j[field],
                     a,b,z.If(x,b,0),z.Int("unvisited_"+field)))
    specs.append(subset(project,"Sane single gain",gains,p["balances.total"],q["total"],
        p["balances.part"],q["part"],z.If(x,q["part"],0),p["others"]))
    return specs


def coverage(project,refs):
    a,b,payment = relation(project,"vault_record",refs)
    lanes = ("capital","locked","pool","cross","rewards","buffer")
    old,new = a["balances.vault"],b["vault"]
    before,after = sum(a["balances."+k] for k in lanes),sum(b[k] for k in lanes)
    hit = z.Bool("payment_chosen")
    rest,prior,post,selected,vault,credit = z.Ints("others prior post selected vault credit")
    specs = [subset(project,"StaysSane payment",payment,old,new,before,after,
                    z.If(hit,after,0),rest)]
    # Internal steps use equality of the entire changed set. In
    # particular one selected gain may exceed its own incoming record.
    specs.append(subset(project,"StaysSane redistribution",
        z.And(words(vault),prior>=0,post==prior,selected>=0,selected<=post),
        vault,vault,prior,post,selected,rest))
    specs.append(subset(project,"StaysSane untouched or outside credit",
        z.And(words(vault,credit),vault+credit<=MAX),vault,vault+credit,Z,Z,Z,rest))
    specs.append(subset(project,"StaysSane empty vault",rest==0,Z,Z,Z,Z,Z,rest))
    return specs


def frames(project,refs):
    _,after,sol = relation(project,"live_lamports",refs)
    prove("StaysSane zero lamport cleanup",z.And(sol,after["sol"]==0),after["live"]==0)
    # For 13, the position's *own* DEX must be sane. Equality of
    # loaded market key and the key of that row then determines its
    # DEX even when we started from a different, watched DEX.
    # The selected key and its four words have already been checked
    # in current_dex.cleared. Read the native frame on a foreign DEX.
    i,j,isolated = relation(project,"dex_isolation",refs)
    prove("KeepsSane 13 foreign data and vault",isolated,z.And(
          i["writer"]!=j["exchange"],j["datum"]==i["balances.datum"],
          j["vault"]>=i["balances.vault"]))
    # Record membership is preserved under a clock change, rollback,
    # third-party credit or a freeze/thaw. A fresh DEX has no linked
    # records, by the prior record provenance invariant.
    now,later,premium = z.Ints("now later premium")
    prove("StaysSane premium at or before a later slot",
          z.And(words(now,later,premium),premium<=now,later>=now),premium<=later)
    a,b,event = relation(project,"real_dex",refs)
    prove("StaysSane no pre-existing linked record",z.And(event,a["event"]==1),z.And(
          a["balances.dex_exists"]==0,a["balances.names_dex"]==0,b["names_dex"]==0,
          b["dex_exists"]==1))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER,"Reached pins")
    hashes,sources = {},{}
    for tag in TAGS:
        key = str(tag)
        raw = (project/rows[key]["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(digest==rows[key]["source_sha256"]==history["selectors"][key]["source_sha256"]
                ==build["bindings"][key]["source"],"Reached source "+key)
        hashes[key],sources[tag] = digest,raw.decode("ascii")
    refs,uses = {},{}
    references()
    cons()
    contracts = [trade(project,refs,i) for i in (11,15,23)]
    contracts.extend(walk(project,refs,i) for i in (10,12))
    contracts.append(retired(project,sources))
    contracts.extend(holdings(project,refs))
    contracts.extend(coverage(project,refs))
    frames(project,refs)
    # Require the actual reports for this invocation. Selector sets for
    # header, count, SOL, limits and fund writers are checked by their
    # source modules against the generated memory footprint.
    for name in ("sane","slots","headers","count_trade","counts","flat","market_limits",
                 "walk_call","walk_total","offer_call","lending","live","vault","internal",
                 "walk_cash","trade_cash","premium","funding","signers","dex","release"):
        result = json.loads((project/("current-"+name+".json")).read_bytes())
        reports = list(result.get("contracts",[]))
        cases = result.get("selectors",{})
        if isinstance(cases,list):
            require(all(str(n) in hashes for n in cases),"missing selector "+name)
            cases = {}
        for key,item in cases.items():
            if "source_sha256" in item:
                require(hashes[key]==item["source_sha256"],"mismatched selector "+name)
            reports.extend(item.get("contracts",[]))
            if isinstance(item.get("contract"),dict):
                reports.append(item["contract"])
        require(reports,"missing discharge "+name)
        for report in reports:
            file = report["file"]
            if file in refs:
                require(refs[file]==report["sha256"] and report["verification"]["status"]=="proved",
                        "changed contract "+file)
                uses.setdefault(file,set()).add(name)
    require(set(uses)==set(refs),"missing native relation "+str(set(refs)-set(uses)))
    return dict(targets=["Headline.KeepsSane","Headline.StaysSane"],scope=__doc__,
        contracts=contracts,source_sha256=hashes,relations=refs,
        uses={file:sorted(names) for file,names in uses.items()},
        assumptions=["Sane before a successful step on the watched DEX, all DEXes on 13.",
                     "OnlyItSigns for the vault clause. Declared SPL initialization and external effects.",
                     "Source frame, stable identities, account loading and arithmetic cuts in the linked reports."],
        history_proved=False,formal_equivalence=False)
