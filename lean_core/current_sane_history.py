"""HistoryPath and Tallied constructor checks over decoded Core transitions.

Prove the base from StartsNew. For time, reap and other, specialize the
account and SPL frame rules to any watched key, including reassignment of
empty storage, token credits and freezing. For ours, join the generated
local projections at their written rows, heldIn sums and token surplus.
Keep arbitrary initial Sane separate from the provenance and protected
vault invariant needed only in Reached. Prepend a step to an arbitrary
Tallied suffix with the actual charge of each guarantee.

Conditional on the source projections and their identity, traversal,
arithmetic, loading, external program and write-frame assumptions. The
constructor obligations do not translate arbitrary VM states into those
projections or establish a simulation of EntryStep.
"""
from hashlib import sha256
import json
import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_backed import sub
from current_core import TAGS
from current_no_rug import margins, relation
from current_tallied import cost
from current_trading import observe
from source_init import CLASSIC, Creation, key

ZERO = z.IntVal(0)
ONE = z.IntVal(1)
STAYS = "Headline.StaysSane"
KEEPS = "Headline.KeepsSane"
LOCK = "NoRugText.LockStays"
GAINS = "NoRugText.GainsStayBacked"
BUFFER = "NoRugText.BankruptcyBufferStays"


def quiet(project):
    # One arbitrary data word includes any chosen lane of a public key.
    # AcctOrEmpty on an absent key has owner zero and empty data.
    pid,d,k,slot,now = z.Ints("pid dex key slot now")
    fields = "owner size magic home datum premium sol".split()
    def view(prefix):
        return {n:z.Int(prefix+n) for n in fields}
    a,b = view("old_"),view("new_")
    def records(v):
        def record(size,magic,match):
            return z.And(v["owner"]==pid,v["size"]==size,v["magic"]==magic,match)
        return (record(80,1480934480,k==d),record(472,1347701581,v["home"]==d),
                record(904,1330398800,v["home"]==d))
    old,new = records(a),records(b)
    bounds = z.And(pid!=0,words(slot,now,*(v[n] for v in (a,b)
                   for n in ("size","magic","datum","premium","sol"))))
    prove("StartsNew no Core records at any key",z.And(bounds,a["owner"]!=pid),
          z.Not(z.Or(*old)))
    data = z.And(*(a[f]==b[f] for f in fields if f!="sol"))
    same = z.And(data,a["sol"]==b["sol"])
    # AgaveExternalIxStep. Changing a foreign owner to pid requires
    # zeroed data. It cannot install even the first four marker bytes.
    other = z.And(now==slot,
        z.Implies(a["owner"]==pid,z.And(data,a["sol"]<=b["sol"])),
        z.Implies(z.And(a["owner"]!=pid,b["owner"]==pid,b["size"]>=4),b["magic"]==0))
    reap = z.And(now==slot,z.If(a["sol"]==0,
                 z.And(b["owner"]==0,b["size"]==0,b["sol"]==0),same))
    cases = [("nil",z.And(now==slot,same)),("time",z.And(now>=slot,same)),
             ("reap",reap),("entry.other",other)]
    sane = z.And(z.Implies(z.Or(*old),a["sol"]>0),
                 z.Implies(old[1],a["premium"]<=slot))
    out = []
    for name,rule in cases:
        dom = z.And(bounds,rule,sane)
        prove("HistoryPath."+name+" exact record membership",dom,z.And(
              *(x==y for x,y in zip(old,new,strict=True)),now>=slot,
              z.Implies(z.Or(*new),z.And(data,b["sol"]>0)),
              z.Implies(new[1],b["premium"]<=now)))
        out.append(observe(project,"sane_history_frame",4,
             dict(next_sol=b["sol"],next_slot=now),
             dict(sol=a["sol"],slot=slot,datum=a["datum"],premium=z.If(old[1],a["premium"],0)),
             dict(sol=b["sol"],slot=now,datum=b["datum"],premium=z.If(new[1],b["premium"],0)),
             z.And(dom,z.Or(*old)),"HistoryPath."+name+" live records"))
    return out


def typed_steps(project,refs,source):
    # RemoveEmptied need not agree with committed on arbitrary keys.
    # On each typed key the successful live_lamports cases suffice.
    a,b,live = relation(project,"live_lamports",refs)
    same = z.Bool("SameAcct")
    removed = z.And(b["sol"]==0,z.Not(same))
    after = z.If(removed,0,b["live"])
    prove(KEEPS+" committed versus after on typed records",live,
          z.And(after==b["live"],z.Implies(after!=0,b["sol"]>0)))
    # The extra provenance invariant starts empty. Initializing a DEX
    # at an unused address therefore cannot inherit any liabilities.
    x,y,event = relation(project,"real_dex",refs)
    p = Creation(source)
    v = p.meta["vault"]
    fresh = z.And(*p.domain,p.ok,event,x["event"]==1)
    rec = p.account
    prove(STAYS+" InitDex, Numbered and protected vault base",fresh,z.And(
          y["dex_exists"]==1,y["names_dex"]==0,p.after["dex",72,8]==1,
          p.after["dex",0,4]==1480934480,p.meta["dex"]["lamports"]>0,
          v["size"]==0,v["owner"]==0,p.balance>0,p.owner==key(CLASSIC),
          rec[0,32]==p.after["dex",8,32],rec[32,32]==p.after["dex",40,32],
          rec[32,32]==v["key"],rec[64,8]==0,rec[108,1]==1,
          rec[72,36]==0,rec[109,12]==0,rec[129,36]==0))
    watched = z.Int("prior_vault")
    prove(STAYS+" fresh account distinct from every live SPL vault",
          z.And(fresh,z.Implies(watched==v["key"],v["size"]==165)),watched!=v["key"])
    # For a watched market the counter may increase on another opening.
    # Closing a market does not make its number available again.
    h,j,advance = relation(project,"dex_stays",refs)
    num = z.Int("old_market_id")
    prior = h["balances.next_id"]
    created,closed = x["event"]==2,x["event"]==3
    dom = z.And(event,advance,x["balances.dex_exists"]==1,prior>0,words(num),
          z.Implies(x["balances.names_dex"]==1,z.And(num>0,num<prior)),
          z.Implies(created,h["opens"]==1))
    post = z.If(created,prior,z.If(closed,0,num))
    prove(STAYS+" previously live DEX and arbitrary market",dom,z.And(
          y["dex_exists"]==1,j["quote"]==h["balances.quote"],j["vault"]==h["balances.vault"],
          j["next_id"]>=prior,z.Implies(y["names_dex"]==1,z.And(post>0,post<j["next_id"])),
          z.Implies(created,post<j["next_id"])))
    prove(STAYS+" opening from the old counter",z.And(dom,created),post+1==j["next_id"])


def portfolio(project,refs):
    a,b,row = relation(project,"reached_position",refs)
    side,units,pnl = b["side"],b["basis"],b["gain"]
    flat = side==0
    active = b["active"]!=0
    # Physical zeroes outside this projection are checked by the
    # erasure and creation proofs in current_reached and current_slots.
    prove(KEEPS+" occupied or cleared projection",row,z.And(
        z.Implies(z.Not(active),z.And(*(v==0 for v in b.values()))),
        z.Implies(active,z.And(b["number"]==a["market_id"],b["number"]!=a["other_id"],
          z.Or(z.Not(flat),pnl>0),z.Or(flat,side==1,side==2),flat==(units==0),
          z.Implies(z.Not(flat),a["status"]!=2),b["mm"]<=2**57,b["im"]<=2**57))))
    f,g,clip = relation(project,"flat_columns",refs)
    cols = ("locked","mm","im")
    joint = z.And(row,clip,f["occupied"]==b["active"],f["side"]==side,
                  *(f["balances."+c]==b[c] for c in cols))
    prove(KEEPS+" same stored row retains each SumsExact lane",joint,
          z.And(*(g[c]==b[c] for c in cols)))
    # Untouched active bytes need not be one. The flat-columns fixed
    # point converts the physical column sum into sumOf over taken slots.
    x,y,header = relation(project,"header_column",refs)
    for c in cols:
        prove(KEEPS+" zero inactive contribution "+c,
              z.And(clip,g[c]==f["balances."+c]),
              z.Implies(z.Or(f["occupied"]==0,f["side"]==0),g[c]==0))
    flags = z.IntVector("active_byte",8)
    lane = [x["slot"+str(i)] for i in range(8)]
    prove(KEEPS+" all eight contributions to sumOf",z.And(header,*(
          z.Implies(t==0,q==0) for t,q in zip(flags,lane,strict=True))),
          y["total"]==z.Sum(*(z.If(t!=0,q,0) for t,q in zip(flags,lane,strict=True))))

    # Cons of a distinct list. 'tail' consists solely of the other
    # selected writers. All four columns choose the SAME writer.
    chosen = z.Bool("in_subset")
    amounts = dict(longs=z.If(side==1,units,0),shorts=z.If(side==2,units,0),
                   owed=pnl,legs=z.If(flat,0,1))
    before,after,conditions,goal = {},{},[row],[]
    for name,q in amounts.items():
        i,j,r = relation(project,"reached_subset",refs)
        tail = z.Int("tail_"+name)
        conditions.extend([r,tail>=0,tail+q<=i["touched"],
                           i["included"]==tail+z.If(chosen,q,0)])
        before[name] = i["untouched"]+tail
        after[name] = j["selected"]
        goal.append(z.And(j["selected"]==before[name]+z.If(chosen,q,0),
                          j["selected"]<=i["next_limit"]))
    dom = z.And(*conditions)
    prove(KEEPS+" heldIn shared membership and four market bounds",dom,z.And(*goal))
    prove(KEEPS+" flat claims still count",z.And(dom,chosen,active,flat),
          z.And(after["owed"]>before["owed"],after["legs"]==before["legs"]))
    return observe(project,"sane_history_step",4,
          dict(chosen=z.If(chosen,1,0),side=side,units=units,gain=pnl),before,after,
          dom,"HistoryPath.entry.ours heldIn of written rows")


def local_vault(project,limits,address,a,b,there,signed,only,valid):
    """Project every primitive at an arbitrary pre-existing SPL vault."""
    from current_signers import DEBITS
    from source_credit import TARGET
    from current_vault import PAYMENTS
    from rb.language import SPL, address as decode

    effects = json.loads((project/"current-signers.json").read_bytes())["selectors"]
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    require(set(effects)==set(inventory)==set(map(str,TAGS)),"vault footprint changes")
    for tag in TAGS:
        item = effects[str(tag)]
        require(item["source_sha256"]==inventory[str(tag)]["source_sha256"],"vault frame binding")
        op = (["SPL signed by payer"] if tag in TARGET else
              ["SPL signed by vault PDA"] if tag in DEBITS else
              ["initialize token account"] if tag==0 else
              ["close Core record, credit lamports"] if tag in (19,26,27) else
              ["matcher without a forwarded signer"] if tag==23 else [])
        require(item["primitives"]==op,"unexpected local vault primitive "+str(tag))
        if tag not in (0,2):
            require("dex" not in item["direct_data_writes"],"DEX mint or vault overwritten")
    require(PAYMENTS==set(TARGET)|DEBITS,"missing SPL route")
    spl = int.from_bytes(decode(SPL),"little")
    require(spl==key(CLASSIC),"token program identity")
    pre = z.And(limits,only,valid)
    # Every direct destination has a record length proved by footprint.
    # InitDex has a zero-length fresh target, its payer has to sign.
    size,target,matcher,payer = z.Ints("record_size local_target matcher_pid init_payer")
    alias = z.Implies(target==address,size==a["size"])
    direct = z.And(pre,alias,z.Or(size==80,size==472,size==904))
    prove(STAYS+" direct record and close source disjoint",direct,target!=address)
    prove(STAYS+" init system targets and signer disjoint",
          z.And(pre,alias,size==0,z.Implies(payer==address,signed)),
          z.And(payer!=address,target!=address))
    # Only the pre-CPI checks are used. A changed reply owner is immaterial.
    prove(STAYS+" matcher writable context disjoint before invoke",
          z.And(pre,matcher!=spl,z.Implies(target==address,a["program"]==matcher)),target!=address)

    # Classic SPL TransferChecked on a non-native self-owned token
    # account with no delegate writes only the amount word at 64.
    layout = {"mint":(0,32),"auth":(32,64),"delegate":(72,76),"state":(108,109),
              "native":(109,113),"close":(129,133)}
    i = z.Int("protected_byte")
    prove(STAYS+" SPL transfer cannot touch protected bytes",
          z.Or(*(z.And(i>=lo,i<hi) for lo,hi in layout.values())),
          z.And(i>=0,i<165,z.Or(i<64,i>=72)))
    src,dst,qty,rent,change = z.Ints("spl_src spl_dst spl_qty credited_rent local_case")
    # Cases are unchanged, rent credit, payer deposit and PDA payment.
    # Include the case when a different DEX pays to this account.
    transfer = z.Or(change==2,change==3)
    outgoing = z.And(transfer,src==address)
    incoming = z.And(transfer,dst==address)
    affected = z.Or(outgoing,incoming)
    token_delta = z.If(incoming,qty,0)-z.If(outgoing,qty,0)
    require(all(hi<=64 or lo>=72 for lo,hi in layout.values()),"overlapping token fields")
    effect = z.And(pre,words(qty,rent),change>=0,change<=3,
        z.Implies(transfer,src!=dst),
        z.Implies(affected,a["state"]==1),
        z.Implies(z.And(change==2,outgoing),z.Or(signed,a["delegate"]!=0)),
        b["program"]==a["program"],b["size"]==a["size"],
        b["sol"]==a["sol"]+z.If(change==1,rent,0),
        b["tokens"]==a["tokens"]+token_delta,
        *(b[n]==a[n] for n in layout))
    for label,case in (("retained",change==0),("credited rent",z.And(change==1,rent>0)),
                       ("deposit",z.And(change==2,incoming)),("debit",z.And(change==3,outgoing)),
                       ("other DEX credit",z.And(change==3,incoming)),("frozen",a["state"]==2)):
        prove(STAYS+" own entry "+label,z.And(effect,case),z.And(
              there(b),b["sol"]>=a["sol"],z.Implies(change!=3,b["tokens"]>=a["tokens"]),
              z.Implies(a["state"]==2,b["tokens"]==a["tokens"])))
    return effect,change


def vault(project,refs):
    # Project VaultIsThere and the stronger funded condition used in
    # the induction. In particular freezing changes the state, not
    # the amount, mint, authority, native, delegate or close options.
    spl = key(CLASSIC)
    burn = key("1nc1nerator11111111111111111111111111111111")
    address,mint = z.Ints("vault_address vault_mint")
    names = "program size state mint auth native delegate close sol tokens".split()
    def account(prefix):
        return {n:z.Int(prefix+n) for n in names}
    a,b = account("vault_before_"),account("vault_after_")
    def token(x):
        return z.And(x["program"]==spl,x["size"]==165,z.Or(x["state"]==1,x["state"]==2))
    def there(x):
        return z.And(token(x),x["mint"]==mint,x["auth"]==address,
              *(x[n]==0 for n in ("native","delegate","close")),x["sol"]>0)
    limits = z.And(words(a["sol"],a["tokens"],b["sol"],b["tokens"]),there(a))
    fixed = z.And(*(b[n]==a[n] for n in names if n not in ("sol","state","tokens")))
    same = z.And(fixed,a["state"]==b["state"],a["tokens"]==b["tokens"])
    more = a["sol"]<=b["sol"]
    signed,can_sign,offcurve,our_pda = z.Bools("signed can_sign offcurve our_pda")
    # OnlyItSigns gives ExternalCannotSign. Even with the very weak
    # TokenRule multisig test the authority is a 165-byte account.
    valid = z.And(z.Implies(signed,can_sign),
                  z.Implies(z.And(offcurve,our_pda),z.Not(can_sign)))
    only = z.And(offcurve,our_pda,address!=0,address!=burn)
    alternatives = z.Or(signed,a["size"]==355,a["delegate"]!=0,a["close"]!=0,
                         a["auth"]==0,a["auth"]==burn)
    kept = z.And(token(b),fixed,more,z.Or(a["tokens"]<=b["tokens"],a["native"]!=0))
    outside = z.And(valid,only,z.Or(kept,alternatives))
    # Other programs cannot change SPL data, and the account owner
    # rule prevents debiting SOL. Time preserves it and reap skips it.
    ext = z.And(limits,z.Or(outside,z.And(same,more)))
    prove(STAYS+" OnlyItSigns and TokenAccountRule",ext,
          z.And(there(b),a["tokens"]<=b["tokens"]))
    prove(STAYS+" freeze or thaw",z.And(ext,a["state"]!=b["state"]),there(b))
    # A distinct chosen set consists of the untouched part plus any
    # subset of the written records. The old VaultCovers applies to
    # the untouched part union ALL writers, not just the chosen ones.
    def check(label,d,old,new,included,rest):
        return observe(project,"sane_history_vault",4,
               dict(next_tokens=b["tokens"],next_sol=b["sol"],next_state=b["state"],
                    prior_written=old,next_written=new,included=included),
               dict(tokens=a["tokens"],sol=a["sol"],state=a["state"],selected=rest),
               dict(tokens=b["tokens"],sol=b["sol"],state=b["state"],selected=rest+included),
               d,label)
    rest = z.Int("untouched_owed")
    specs = [check("HistoryPath external, time and reap",
             z.And(ext,rest>=0,rest<=a["tokens"]),ZERO,ZERO,ZERO,rest)]
    # Local SPL effects for our transfers and token frame effects of
    # all other calls. The store and isolation checks are prerequisites.
    local,change = local_vault(project,limits,address,a,b,there,signed,only,valid)
    prove(STAYS+" local VaultIsThere",local,z.And(there(b),fixed,b["sol"]>=a["sol"]))
    x,y,record = relation(project,"vault_record",refs)
    lanes = ("capital","locked","pool","cross","rewards","buffer")
    old = sum(x["balances."+k] for k in lanes)
    new = sum(y[k] for k in lanes)
    hit = z.Bool("chosen_payment_key")
    d = z.And(local,change>=2,record,x["balances.vault"]==a["tokens"],y["vault"]==b["tokens"],
              rest>=0,rest+old<=a["tokens"])
    specs.append(check("HistoryPath.entry.ours SPL payment",d,old,new,z.If(hit,new,0),rest))
    x,y,subset = relation(project,"reached_subset",refs)
    d = z.And(local,change<2,subset,a["tokens"]==x["balances.limit"],b["tokens"]==y["limit"])
    specs.append(check("HistoryPath.entry.ours changed set",d,x["balances.part"],y["part"],
                       x["included"],x["untouched"]))
    return specs


def prepend(project,refs,label,dom,first,middle,charge):
    # Lean prepends an entry to an arbitrary suffix. The induction
    # hypothesis has the intermediate guarantee as its own left side.
    # The initial minimum with a floor is taken anew in that suffix.
    final,n = z.Ints("final_guarantee suffix_tally")
    base = z.And(dom,n>=0,words(final),middle<=final+n)
    prove(label+" Tallied.entry",base,z.And(
          words(first,middle),charge>=0,first<=final+(charge+n)))
    x,y,step = relation(project,"booked_tally",refs)
    # Native execution adds on the right. Use commutativity and
    # saturation only for its representation, never for the Lean sum.
    bridge = z.And(base,step,x["initial"]==first,x["charge"]==least(charge,MAX),
             x["balances.spent"]==least(n,MAX),x["balances.remaining"]==sub(first,n))
    prove(label+" Tallied.entry natural sum",bridge,z.And(
          y["spent"]==least(charge+n,MAX),y["remaining"]==sub(first,charge+n),
          y["remaining"]<=final))


def kept_position():
    # Sane gives a unique market number in a portfolio. NotSmaller
    # is existential over the POST slots. A transfer may have moved
    # the watched position, and the nonzero active byte need not be 1.
    key0,num,num1,side,raw,mm,floor = z.Ints(
        "watched_market market_id post_market_id side0 raw0 mm0 minimum_mm")
    active,keys,ids,sides,units,margins1,locks = (
        z.IntVector("slot_"+n,8) for n in
        ("active","key","id","side","raw","mm","lock"))
    hit = [z.And(active[i]!=0,keys[i]==key0) for i in range(8)]
    match = [z.And(hit[i],sides[i]==side,units[i]>=raw,margins1[i]>=floor)
             for i in range(8)]
    # Membership in the same market yields the same ID. Distinct
    # occupied slot IDs therefore imply at most one match by KEY.
    sane = z.And(words(num,num1,*units,*locks,*margins1),
           *(z.Implies(hit[i],ids[i]==num1) for i in range(8)),
           *(z.Implies(z.And(active[i]!=0,active[j]!=0),ids[i]!=ids[j])
             for i in range(8) for j in range(i)))
    hits = z.Sum(*(z.If(ok,1,0) for ok in hit))
    prove(LOCK+" Sane unique market key",sane,hits<=1)
    pre = z.And(words(raw,mm),raw>0,z.Or(side==1,side==2),0<=floor,floor<=mm)
    keep = z.And(num==num1,z.Or(*match))
    def in_market(column):
        return z.Sum(*(z.If(ok,v,0) for ok,v in zip(hit,column,strict=True)))
    next_start = z.And(hits==1,in_market(sides)==side,in_market(units)>=raw,
                       in_market(margins1)>=floor,words(in_market(locks)))
    prove(LOCK+" NotSmaller supplies the suffix witness",
          z.And(pre,sane,keep,hits<=1),next_start)
    prove(LOCK+" new physical slot",z.And(pre,sane,keep,hits<=1,match[7]),
          in_market(locks)==locks[7])


def protection(project,refs):
    # Identity is part of the keep predicate. No unresolved condition
    # is added to NotSmaller. The other two clauses use different floors
    # and different groups of surviving portfolios.
    kept_position()
    floor = z.Int("floor")
    a,b,book = relation(project,"booked_position",refs)
    x,y,clip = relation(project,"lock_floor",refs)
    post = z.Int("post_lock")
    old = x["balances.locked"]
    # current_booked.lock_step establishes this join for settled rows.
    # When entryK is retained a settled row has zero price movement.
    d = z.And(book,clip,a["present"]==1,x["loss"]==a["deficit"],
              z.Implies(a["old_entry"]==a["new_entry"],a["deficit"]==0),
              words(post),post>=y["locked"],floor>=0,floor<=x["margin"])
    prepend(project,refs,LOCK,d,least(old,floor),least(post,floor),b["lock_loss"])
    # An unchanged position need not be settled. Its bookedBy is
    # the prior gain even if the current price would realize a loss.
    same = z.And(book,a["present"]==1,a["old_entry"]==a["new_entry"],
                 a["balances.prior"]==a["balances.unpaid"])
    prove(LOCK+" and "+GAINS+" unchanged row",same,
          z.And(b["lock_loss"]==0,b["paid"]==0,b["lost"]==0))
    x,y,buffer = relation(project,"buffer_floor",refs)
    old,new = x["balances.buffer"],y["buffer"]
    charge = cost(old,new,x["balances.legs"],y["legs"])
    # AsksAtLeast imposes no word bound on the mathematical ask.
    # The local 25 projection checks the pre-ask. The post-ask is
    # independently required by keep for the next suffix.
    ask,ask1 = z.Ints("previous_ask next_ask")
    d = z.And(buffer,floor>=0,floor<=ask,floor<=ask1,x["floor"]==least(floor,MAX))
    prove(BUFFER+" paidForBroke",d,y["paid"]==charge)
    prepend(project,refs,BUFFER,d,least(old,floor),least(new,floor),charge)

    # The kept group need not contain the receiving trader. Start with
    # nil and fold the same per-key paid and lost as in the audit.
    op,np,spent = z.Ints("group_before group_after loss_paid")
    def inv(before,after,loss):
        return z.And(before>=0,after>=0,loss>=0,before<=after+loss)
    debit = b["paid"]+b["lost"]
    prior,after = a["balances.prior"],a["balances.unpaid"]
    prove(GAINS+" nil",z.BoolVal(True),inv(0,0,0))
    prove(GAINS+" cons",z.And(book,inv(op,np,spent)),
          inv(op+prior,np+after,spent+debit))
    prove(GAINS+" cons without old position",z.And(inv(op,np,spent),after>=0),
          inv(op,np+after,spent+sub(0,after)))
    f,g = z.Ints("old_funds post_funds")
    # A single payment, including a partial one. Settled claim is the
    # booked amount on the walk as proved in current_booked.walk.
    x,y,pay = relation(project,"gain_funds",refs)
    member = z.Bool("in_group")
    others = z.Int("other_unpaid")
    start = others+z.If(member,prior,0)
    end = others+z.If(member,after,0)
    d = z.And(book,pay,others>=0,others+x["claim"]<=x["balances.outstanding"],
              start<=MAX,b["booked"]==x["claim"],after==x["claim"]-x["paid"],
              f>=0,f<=x["balances.funds"],g>=y["funds"])
    prepend(project,refs,GAINS+" walk",d,least(f,start),least(g,end),z.If(member,debit,0))
    # Both or neither. Sane after the call bounds the monitored sum
    # by the new outstanding total, independent of booking order.
    i,j,joint = relation(project,"trade_joint_gains",refs)
    # StillLive gives valid portfolios for every chosen key. Apply
    # Sane on the same distinct group before and after. The latter
    # bound, including in the joint payment case, follows from the
    # heldIn post relation instead of an assumed post-group bound.
    h,k,subset = relation(project,"reached_subset",refs)
    group = z.And(inv(op,np,spent),op<=h["balances.limit"],np==k["selected"],
                  subset,f>=0,g>=0)
    prove(GAINS+" StillLive suffix unpaidIn",group,z.And(
          words(op,np),np<=k["limit"],words(least(f,op),least(g,np))))
    d = z.And(group,pay,joint,i["funds"]==x["balances.funds"],
              x["balances.outstanding"]==i["balances.owed"],j["owed"]==y["outstanding"],
              x["claim"]==i["balances.left_gain"]+i["balances.right_gain"],
              k["limit"]==j["owed"],f<=i["funds"],g>=y["funds"])
    prepend(project,refs,GAINS+" joint",d,least(f,op),least(g,np),spent)
    d = z.And(group,least(f,h["balances.limit"])<=g)
    prepend(project,refs,GAINS+" pot or frame",d,least(f,op),least(g,np),spent)
    # Tallied.between requires HistoryPath [] so entry is impossible.
    # quiet() proves equality of every watched data word under time
    # and reap. Extend this to any number of these steps and a suffix.
    n,last,end = z.Ints("gone last end")
    x,y,frame = relation(project,"sane_history_frame",{})
    start = x["balances.datum"]
    # For LockStays or BankruptcyBufferStays instantiate datum by the
    # lock or buffer. For gains the per-portfolio datum is unpaidIn.
    prove("Tallied.done",z.And(words(start),floor>=0),z.And(
          least(start,floor)<=start,sub(least(start,floor),0)==least(start,floor)))
    for name,rule in (("time",x["balances.sol"]==y["sol"]),
                      ("reap",x["balances.slot"]==y["slot"])):
        interval = z.And(frame,rule,y["datum"]==end)
        prove("HistoryPath [] "+name+" cons",interval,z.And(
              start==end,y["sol"]>0,x["balances.slot"]<=y["slot"]))
        prove("Tallied.between "+name+" suffix",
              z.And(interval,n>=0,words(last),floor>=0,least(end,floor)<=last+n),
              least(start,floor)<=last+n)
    # On the empty list the group sum is zero. An additional member
    # preserves the sum through each unchanged-account interval.
    prove("Tallied.between gains cons",
          z.And(frame,op>=0,op==np,f>=0,g==f),
          least(f,op+start)==least(g,np+y["datum"]))
    # The withdrawal clause is about a successful call and current
    # margins on its eight rows, not a further history invariant.
    margins(project,refs)


def market(project,refs):
    # The market limit checks handle OI, raw units, active balance,
    # terms, mark, notional, zero-price and share constraints. Complete
    # the joins with the separately checked loan, ratio and rate cuts.
    a,b,pay = relation(project,"sane_lending",refs)
    front = z.Int("maxFrontBps")
    d = z.And(pay,0<=front,front<=10000,z.Implies(front==0,
              z.And(a["balances.lent"]==0,a["ceiling"]==0)))
    prove(KEEPS+" Lending at a payment",d,
          z.And(z.Or(b["pool"]==0,b["lent"]==0),z.Implies(front==0,b["lent"]==0)))
    x,y,resolve = relation(project,"resolve_ratio",refs)
    prove(KEEPS+" Lending and resolved loans at 16",resolve,z.And(
          y["status"]==2,y["lent"]==0,y["numerator"]<=y["denominator"]))
    x,y,funding = relation(project,"funding_left",refs)
    center = 2**62
    def within(v,r):
        return z.And(center-r<=v,v<=center+r)
    prove(KEEPS+" after oracle funding reset",funding,within(y["owed"],x["limit"]))
    # Top, the two time spans and the products used to compute the
    # extension are the arithmetic cuts in current_premium.accrued_limit.
    # Share the old rate, update flag and interval with the actual fill.
    a,b,fill = relation(project,"premium_fill",refs)
    i,j,debt = relation(project,"premium_bound",refs)
    top = z.Int("premium_top")
    active = z.And(a["fee"]!=0,a["moved"]!=0)
    dom = z.And(fill,debt,a["fee"]==i["fee"],a["moved"]==i["moved"],
                a["balances.premium"]==i["old_rate"],a["balances.since"]<=a["slot"],
                0<=top,top<=150000000000,within(i["old_rate"],top),
                z.Implies(active,z.And(within(a["target"],top),within(a["faded"],top))))
    expected = i["balances.bound"]+z.If(active,i["extension"],0)
    result = z.And(b["since"]<=a["slot"],within(b["premium"],top),
                   j["bound"]==expected,within(j["owed"],expected))
    prove(KEEPS+" fill premiumSlot, premium and accrued debt",dom,result)
    prove(KEEPS+" unchanged stamp on zero movement",z.And(dom,a["moved"]==0),
          z.And(result,b["since"]==a["balances.since"],j["owed"]==i["balances.owed"]))


def verify(project,history):
    hashes = {str(t):history["selectors"][str(t)]["source_sha256"] for t in TAGS}
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    source = (project/rows["0"]["output"]).read_bytes()
    require(sha256(source).hexdigest()==hashes["0"],"unbound initializer")
    refs = {}
    contracts = quiet(project)
    typed_steps(project,refs,source.decode("ascii"))
    contracts.append(portfolio(project,refs))
    contracts.extend(vault(project,refs))
    market(project,refs)
    protection(project,refs)

    # Require the named relations from this generation. The same root
    # contracts may discharge several branches of a single constructor.
    uses = {}
    def read(name,specs):
        for spec in specs:
            file = spec["file"]
            if file in refs:
                require(spec["sha256"]==refs[file] and spec["verification"]["status"]=="proved"
                        and spec["verification"]["accepting_paths"],"stale relation "+file)
                uses.setdefault(file,set()).add(name)
    for name in ("reached","booked","no_rug","market_limits","headers","flat","live","dex",
                 "lifetime","vault","tallied","lock","withdraw","equity","lending","premium","funding"):
        item = json.loads((project/("current-"+name+".json")).read_bytes())
        if name in ("reached","no_rug","market_limits"):
            require(item["source_sha256"]==hashes,"history binding "+name)
        read(name,item.get("contracts",[]))
        if name in ("equity","premium"):
            for k,case in item["selectors"].items():
                require(case["source_sha256"]==hashes[k],"selector binding "+name)
                read(name,case["contracts"])
    resolved = json.loads((project/"current-source.json").read_bytes())["checks"]["current_resolve"]
    require(resolved["source_sha256"]==hashes["16"],"resolution binding")
    read("resolve",[resolved["contract"]])
    require(set(uses)==set(refs),"missing history relations "+str(set(refs)-set(uses)))
    return dict(scope=__doc__,targets=[KEEPS,STAYS,LOCK,GAINS,BUFFER,"Withdraw.LeavesTheInitialMargin"],
        source_sha256=hashes,contracts=contracts,relations=refs,
        uses={k:sorted(v) for k,v in uses.items()},
        constructors={"HistoryPath":["nil","entry.ours","entry.other","reap","time"],
                      "Tallied":["done","entry","between"]},
        assumptions=["KeepsSane uses incoming Sane on the watched DEX, all DEXes on selector 13.",
            "Reached starts unowned with positive SOL on present accounts and a non-system program.",
            "OnlyItSigns for VaultIsThere and VaultCovers. SPL and external account effects as modeled.",
            "Successful entry projections in reached and booked, including ordered stores, identity, "
            "active-byte and arithmetic cuts, margin and market limits and CPI assumptions.",
            "Each Tallied entry keeps its own NotSmaller, StillLive or AsksAtLeast predicate."],
        history_proved=False,formal_equivalence=False)
