"""Owner exits on a common map of decoded records.

Specialize SumsExact and VaultCovers at the leavers. Check the actual
withdrawal and its eight reads without any oracle or quotient hypotheses.
Use the generated writes in the next member's reads, including for a
repeated destination. At the empty table use that same withdrawal, even
at zero, as the input to the generated owner close.

This connects Released to the signed part of Exit. It uses the Reached consequences proved
on decoded projections, the token and owner premises of Exit and the
SPL and account-close primitive semantics. It does not establish the
unsigned release schedule, the ABI loader, or an SVM simulation.
"""
import json

import z3 as z
from rb.language import address

from backing_invariants import MAX, prove, require, words
from current_exit import sums_exact, zero_balances
from current_exit_history import Native, instruction, keys, payment, val
from current_records import PFLO
from source_close import Close
from source_lookup import FLAG, parse
from source_market import fits
from source_payout import SPL


SOL, SIZE, PROGRAM, EXEC = -1, -2, -3, -4
TOKEN = int.from_bytes(address(SPL), "little")
ROWS = tuple(range(136, 904, 96))


def check(label, pre, *goals):
    prove("Exit records " + label, pre, z.And(*goals), "QF_UFLIA", timeout_ms=45000)


def receive(r, dex, p, dest):
    mint, vault, owner = r(dex,8), r(dex,40), r(p,40)
    return z.And(z.Distinct(dex,p,owner,dest,mint,vault,TOKEN),
                 r(dest,SIZE)==165,r(dest,PROGRAM)==TOKEN,r(dest,EXEC)==0,
                 r(dest,0)==mint,r(dest,108)==1,r(dest,109)==0,r(dest,SOL)>0)


def exchange(r, pid, dex):
    mint, vault = r(dex,8), r(dex,40)
    return z.And(
        r(dex,PROGRAM)==pid,r(dex,SIZE)==80,r(dex,0)==int.from_bytes(b"PDEX","little"),
        # TokenInOrder.
        r(mint,PROGRAM)==TOKEN,r(mint,SIZE)==82,r(mint,45)==1,
        r(mint,44)==r(dex,5),r(vault,EXEC)==0,r(vault,108)==1,
        # VaultIsThere at this very vault, including self-authorization.
        r(vault,PROGRAM)==TOKEN,r(vault,SIZE)==165,r(vault,SOL)>0,
        r(vault,0)==mint,r(vault,32)==vault,r(vault,72)==0,
        r(vault,109)==0,r(vault,129)==0)


def instance(expr, pairs):
    return z.simplify(z.substitute(expr,*pairs))


def store(r, updates):
    def at(key, offset):
        x = r(key,offset)
        for k,o,value in updates:
            x = z.If(z.And(key==k,offset==o),value,x)
        return z.simplify(x)
    return at


def lists():
    # Simultaneous induction for the whole suffix and its restriction
    # to one destination. Neither sum is an independent transaction input.
    free, locked, total, owed, paid = z.Ints("free locks total owed paid")
    key, to = z.Ints("address to")
    def inv(t,o,p):
        return z.And(0<=p,p<=t,t<=o)
    check("empty owedByAll and paidTo",z.BoolVal(True),inv(0,0,0))
    ask = free!=0
    credit = z.If(z.And(ask,key==to),free,0)
    check("cons of owedByAll, free and paidTo",z.And(inv(total,owed,paid),words(free,locked)),
          inv(free+total,free+locked+owed,paid+credit),
          credit==z.If(key==to,free,0))
    # The common stronger room hypothesis in the two market exits
    # entails exactly the per-recipient premise of EverybodyCanLeave.
    tokens, vault = z.Ints("tokens held")
    check("room after unsigned release",
          z.And(inv(total,owed,paid),words(tokens,vault),owed<=vault,tokens+vault<=MAX),
          tokens+paid<=MAX)


def last_direction(native,p,admissible):
    """Consume the exact untouched suffix at 13, then supply 16.

    Track one arbitrary market through the list. The remaining rows
    may have either direction, be flat or absent. The empty directional
    suffix says nothing about unpaid gains. CountsAreExact is required
    at this Exit cut, never as a hypothesis of KeepsSane.
    """
    from current_records import MKTP

    name = "market"
    old = lambda off:p.before[name,off,8]
    out = lambda off:p.after[name,off,8]
    k = p.meta[name]["key"]
    units = p.original[48]
    s = p.side
    rest = z.IntVector("unprocessed",3)
    # A list with no sided position has no raw units. This is separate
    # from the converse, which no release step needs.
    def shape(l,r,n):
        return z.And(words(l,r,n),z.Implies(n==0,z.And(l==0,r==0)))
    long,short,legs = z.Ints("next_long next_short next_legs")
    u,t = z.Ints("head_units head_side")
    prove("Exit remaining directions empty",z.BoolVal(True),shape(0,0,0))
    cols = lambda side,raw:(z.If(side==1,raw,0),z.If(side==2,raw,0),z.If(side==0,0,1))
    head = cols(t,u)
    sums = [x+y for x,y in zip((long,short,legs),head,strict=True)]
    prove("Exit remaining directions cons",
          z.And(shape(long,short,legs),0<=t,t<=2,words(u,*sums)),shape(*sums))
    domain = z.And(admissible,p.before[name,4,1]==1,
           old(320)<=old(336),old(328)<=old(344),shape(*rest),
           *(old(off)==x+y for off,x,y in zip((336,344,352),rest,cols(s,units),strict=True)))
    clear = native("count_market",k,dict(erased=1),dict(long_raw=old(336),
            short_raw=old(344),legs=old(352),side=s,units=units))
    facts = z.And(p.ok,clear.admit,clear.side==0,clear.units==0,
           out(320)<=out(336),out(328)<=out(344),
           *(z.And(out(off)==x,x==y) for off,x,y in zip((336,344,352),rest,
                (clear.long_raw,clear.short_raw,clear.legs),strict=True)))
    prove("Exit 13 leaves precisely the other directions",domain,facts,timeout_ms=60_000)
    # Every still live market sees either the same directional suffix
    # or the tail just proved. Flat and absent heads require no clear.
    l,r,n = z.Ints("residual_long residual_short residual_count")
    i,j = z.Ints("open_long open_short")
    empty = z.And(shape(l,r,n),words(i,j),i<=l,j<=r,n==0)
    prove("Exit exact terminal directional suffix",empty,z.And(i==0,j==0,l==0,r==0))
    # The only market writes on 13 are in [320,360). Instantiate the
    # resolve call with the five actual outputs, rather than five zeros.
    require(all(q!=name or (320<=offset and offset+width<=360)
                for q,offset,width in p.written),"13 changed a resolution input")
    since,now,pool,cross,lent,buffer,reward,due,num,den = z.Ints(
           "since later pool cross loan buffer fees unpaid numerator denominator")
    tags = dict(zip(("cross_key","buffer_key","reward_key"),z.Ints("a b c")))
    final = z.And(domain,facts,rest[2]==0,
        words(since,now,pool,cross,lent,buffer,reward,due,num,den),
        since<now,pool+cross+buffer+reward<MAX,
        *(z.Or(v==0,v==1) for v in tags.values()))
    resolved = native("resolve_ratio",k,dict(tag=16,role_count=1,ix_bytes=1,market_bytes=472,
        market_rent=p.meta[name]["lamports"],is_writable=1,is_owned=1,marker=MKTP,
        slot=now,oi_long=out(320),oi_short=out(328),basis_long=out(336),basis_short=out(344),
        positions=out(352),**tags),dict(status=p.before[name,4,1],wind_down_slot=since,
        pool=pool,cross=cross,lent=lent,buffer=buffer,rewards=reward,gains=due,
        numerator=num,denominator=den))
    prove("Exit final 13 hands all five written counters to 16",final,
          z.And(resolved.admit,resolved.status==2,resolved.lent==0,
            resolved.gains==due,resolved.denominator==due,
            resolved.numerator==z.If(pool<due,pool,due)),timeout_ms=60_000)


def pending_claim(native,clear,clear_domain,claim,read,claim_domain,claim_step,share):
    """Send the actual slot and surviving words through 13 and 17."""
    from current_records import MKTP
    from source_claim import M, P, promises

    def key(row):
        return sum(row[16+8*i]*2**(64*i) for i in range(4))
    def pending(p,m,j,row,wire):
        return z.And(keys(p,m),p!=m,0<=j,j<8,words(*row.values()),
            row[0]/256%256==0,row[48]==0,row[72]==0,row[80]==0,row[88]==0,
            z.If(row[64]==0,z.And(wire==0,row[0]%256==0),
                 z.And(row[0]%256!=0,key(row)==m,wire==17+256*j)))
    def witness(p,j,cash,total,row):
        return native("exit_history_row",p,dict(slot=j),
             dict(cash=cash,locked=total,stake=row[88],units=row[48],
                  gain=row[64],clear=0,wire=0))

    # A directional row after the walk requires 13. Bind its actual
    # index, key, capital, lock and all twelve words to the next phase.
    port, market = clear.meta[P]["key"],clear.meta["market"]["key"]
    before = clear.before
    a = witness(port,clear.i,before[P,104,8],before[P,112,8],clear.original)
    prove("Exit 13 produces the exact pending claim or an empty row",clear_domain,
          z.And(clear.ok,a.admit,a.clear==13,a.cash==clear.after[P,104,8],
                a.locked==clear.after[P,112,8],a.gain==clear.row[64],
                pending(port,market,clear.i,clear.row,a.wire)),timeout_ms=60000)

    # An already-flat position can skip 13, including at a market which
    # was resolved before this exit started. Its retained gain is positive.
    row = {o:z.Int("pending_word_"+str(o)) for o in range(0,96,8)}
    j,wire = z.Ints("original_slot claim_wire")
    p,m = claim.meta[P]["key"],claim.meta[M]["key"]
    cash,total = claim.before[P,104,8],claim.before[P,112,8]
    gain = row[64]
    flat = z.And(keys(p,m),p!=m,0<=j,j<8,words(cash,total,*row.values()),cash+total<=MAX,
                 row[0]%256!=0,row[0]/256%256==0,key(row)==m,gain>0,
                 row[48]==0,row[72]==0,row[80]==0,row[88]==0)
    b = witness(p,j,cash,total,row)
    prove("Exit flat survivor needs only 17",flat,
          z.And(b.admit,b.clear==0,b.cash==cash,b.locked==total,pending(p,m,j,row,b.wire)))

    # Other rows in the same portfolio may have been processed since
    # the clear. Read the CURRENT capital and market pots. The selected
    # row and its index survive intervening writes to other slots.
    i,o = z.Ints("other_slot limb")
    prove("Exit separate slots preserve every pending limb",
          z.And(0<=i,i<8,0<=j,j<8,i!=j,0<=o,o<96),
          z.Or(136+96*j+o<136+96*i,136+96*j+o>=136+96*(i+1)))
    first = row[0]
    loads = {0:first%256,1:first/256%256,2:first/65536%65536,
             4:first/2**32,8:row[8],16:key(row),
             **{o:row[o] for o in (48,56,64,72,80,88)}}
    bind = [(claim.ix[0,1],wire%256),(claim.ix[1,1],wire/256)]
    bind.extend((x,loads[o]) for (o,n),x in claim.leg.items())
    def on_row(expr):
        return instance(expr,bind)
    f = claim.before
    amt = lambda o: f[M,o,8]
    # Use the bound variables of current_release.claim_state, specializing
    # them below to the very product and quotient of the generated code.
    wide,q = z.Ints("share_product share_floor")
    resolved = z.And(*(fits(x,n) for (_,o,n),x in f.items()),
          words(claim.clock,claim.meta[P]["lamports"],claim.meta[M]["lamports"]),
          claim.meta[P]["lamports"]>0,claim.meta[M]["lamports"]>0,claim.length==904,
          f[P,0,4]==PFLO,f[M,0,4]==MKTP,f[P,8,32]==f[M,16,32],f[M,4,1]==2,
          gain<=amt(376),amt(408)<=amt(416),
          cash+total+amt(360)+amt(368)+amt(392)+amt(400)<MAX)
    # The interval is the consequence of Covered and the Euclidean
    # quotient proved by current_exit_join.arithmetic, including d=0.
    bounds = z.And(0<=wide,wide<=MAX**2,0<=q,q<=gain,q<=amt(360),
                   z.Implies(amt(416)==0,q==0))
    pre = z.And(pending(p,m,j,row,wire),gain>0,resolved,bounds)
    decoded = on_row(claim_domain)
    prove("Exit physical survivor supplies all generated inputs of 17",pre,
          z.And(decoded,wire%256==17,wire/256==j),timeout_ms=45000)
    collect = native("exit_collect",p,dict(share=share),
              dict(capital=cash,gain=gain,owed=amt(376),pool=amt(360),
                   numerator=amt(408),denominator=amt(416)))
    effects = z.And(on_row(claim_step),collect.admit,
          collect.capital==on_row(read(claim.after[P,104,8])),
          collect.owed==on_row(read(claim.after[M,376,8])),
          collect.pool==on_row(read(claim.after[M,360,8])),
          *(on_row(read(v))==0 for _,v in claim.clear))
    prove("Exit source claim clears this row and pays the portfolio",pre,effects,
          timeout_ms=60000)
    _,_,product,ratio = promises(claim)
    product,ratio = z.substitute(product,*bind),z.substitute(ratio,*bind)
    exact = z.If(amt(416)==0,0,ratio)
    require(z.eq(product,gain*amt(408)) and z.eq(ratio,product/amt(416)),
            "Exit pending claim quotient")
    statement = z.Implies(pre,z.And(decoded,effects))
    applied = z.substitute(statement,(wide,product),(q,exact))
    # Replace the outer division first, then its product, to leave
    # unrelated occurrences of the same position and market untouched.
    restored = z.substitute(z.substitute(applied,(exact,q)),(product,wide))
    require(z.eq(restored,statement),"Exit pending specialization")


def unsigned_sources(project,history,native):
    """Prove that a physical row after an unsigned call either has the
    same active reference or is empty. Check each allowed write shape.
    """
    from current_exit_history import UNSIGNED
    from current_release import clear_state, claim_state
    from source_walk import parse as parse_walk

    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    sources = {}
    for tag in UNSIGNED:
        key = str(tag)
        sources[tag] = (project/inventory[key]["output"]).read_text(encoding="ascii")
        frame = history["selectors"][key]
        spans = frame["portfolio_write_ranges"]
        # Together with Native's no-close, no-external-call and no-DEX
        # conditions, this is the frame used below for the whole prefix.
        require(all(a>=104 or 4<=a<b<=8 for _,a,b in spans),
                "unsigned portfolio identity "+key)
        if tag in (14,16):
            require(not spans,"market-only operation "+key)

    # Both walk interpreters reject a partial update before byte 56.
    # Their only other outcome is the twelve-word zeroing loop. Reject
    # any extra indirect store outside that checked pass.
    for tag in (10,12):
        middle,tail = parse_walk(sources[tag],tag,count_closes=tag==12)
        require(all("store" not in s for s in middle+tail),"walk stores outside visit")
    header = z.Int("walk_position_header")
    wipe = z.Bool("walk_wipes_position")
    parts = z.IntVector("walk_market_lane",4)
    def key(row):
        return sum(row[16+8*i]*2**(64*i) for i in range(4))
    def same(old,new):
        return z.Implies(new[0]%256!=0,z.And(old[0]%256!=0,key(new)==key(old)))
    original = {0:header,**{16+8*i:v for i,v in enumerate(parts)}}
    visited = {o:z.If(wipe,0,v) for o,v in original.items()}
    check("walk identity through any visit",words(header,*parts),same(original,visited))
    clear,_,clear_domain,_ = clear_state(sources[13])
    last_direction(native,clear,clear_domain)
    prove("Exit actual surviving key after 13",clear_domain,same(clear.original,clear.row),
          timeout_ms=45000)
    claim,read,domain,effect,share = claim_state(sources[17])
    pending_claim(native,clear,clear_domain,claim,read,domain,effect,share)
    require([o for o,_ in claim.clear]==list(range(0,96,8)),"claim row shape")
    prove("Exit actual erasure at 17",domain,z.And(*(read(v)==0 for _,v in claim.clear)))
    # An arbitrary sequence of these writes, including a different
    # holder or another slot. Keep the key's four limbs in LE order.
    p,q,i,j = z.Ints("owner_portfolio touched_portfolio position_index written_index")
    a,b,c = z.Ints("first_flag prior_flag next_flag")
    x,y,t = z.Ints("first_key prior_key next_key")
    hit = z.And(p==q,i==j)
    cell = z.And(keys(p,q),0<=i,i<8,0<=j,j<8)
    check("physical slot address",cell,(8*p+i==8*q+j)==hit)
    def inherited(old,market,new,next_market):
        return z.Implies(new%256!=0,z.And(old%256!=0,next_market==market))
    check("row origin at the empty prefix",cell,inherited(a,x,a,x))
    check("row origin at an arbitrary prefix",
          z.And(cell,inherited(a,x,b,y),z.If(hit,inherited(b,y,c,t),z.And(b==c,y==t))),
          inherited(a,x,c,t))


def release_inputs(r, pid, dex, p, to, typed, sums, covered, empty, submit):
    """Pass from the two whole-market exits to the owner fold."""
    def table(label):
        return z.Function(label,z.IntSort(),z.IntSort(),z.IntSort())
    first, mid, data = (table(name) for name in ("original_chain","unsigned_prefix","new_data"))
    vault, mint = first(dex,40), first(dex,8)
    # Arbitrary updates to all mutable market and portfolio data. This
    # overapproximation permits multi-market writes in the same call.
    def after(k,o):
        modified = z.Or(z.And(mid(k,SIZE)==472,o>=0),
                        z.And(mid(k,SIZE)==904,z.Or(o==4,o>=104)))
        return z.If(modified,data(k,o),mid(k,o))
    def identity(s):
        return z.And(s(p,PROGRAM)==pid,s(p,SIZE)==904,s(p,0)==PFLO,s(p,8)==dex)
    def frozen(s):
        fields = ((dex,(PROGRAM,SIZE,SOL,0,5,8,40)),
                  (p,(PROGRAM,SIZE,SOL,0,8,40)),(mint,(PROGRAM,SIZE,44,45)),
                  (vault,(PROGRAM,SIZE,EXEC,SOL,0,32,64,72,108,109,129)),
                  (to,(PROGRAM,SIZE,EXEC,SOL,0,64,108,109)))
        return z.And(*(s(k,o)==first(k,o) for k,offsets in fields for o in offsets))
    start = z.And(identity(first),exchange(first,pid,dex),receive(first,dex,p,to),
                  first(to,64)+first(vault,64)<=MAX)
    arbitrary = z.Int("any_unsigned_key")
    check("unsigned frame at zero calls",start,frozen(first))
    check("unsigned frame at the next call",z.And(start,frozen(mid)),
          frozen(after),after(arbitrary,SIZE)==mid(arbitrary,SIZE))
    end = z.And(start,frozen(r))
    check("token and beneficiary premises at the later slot",end,
          identity(r),exchange(r,pid,dex),receive(r,dex,p,to),
          r(to,64)==first(to,64),r(dex,40)==vault,
          r(to,64)+r(r(dex,40),64)<=MAX)

    # For one market, membership is equality with that market. For a
    # whole DEX use membership in the list of dead or resolved markets.
    # AllHolders is a condition on the original chain. Released is a
    # condition on the result of the unsigned witness, not on the input.
    member = z.Function("exiting_market",z.IntSort(),z.BoolSort())
    def market(s,o):
        return sum(s(p,o+16+8*i)*2**(64*i) for i in range(4))
    rows = []
    for o in ROWS:
        before, now = first(p,o)%256!=0, r(p,o)%256!=0
        old, new = market(first,o), market(r,o)
        rows += [z.Implies(before,member(old)),
                 z.Implies(now,z.And(before,new==old)),
                 z.Implies(now,z.Not(member(new)))]
    check("Released plus original membership empties the eight rows",z.And(*rows),empty)
    # Reached at the end of Unsigned supplies SumsExact, liveness and
    # VaultCovers on this selection. No separate NoOpenPosition, token
    # capacity, or recipient-validity hypothesis at this boundary.
    check("unsigned post supplies the generated ALL precondition",
          z.And(end,*rows,typed,sums,covered,words(r(to,64))),submit)


def owner_calls(project, native):
    w, leg = parse((project/"lookup.root").read_text(encoding="ascii"),
                   current=True,withdraw_all=True)
    c = Close((project/"close_portfolio.root").read_text(encoding="ascii"))
    r = z.Function("exit_lane",z.IntSort(),z.IntSort(),z.IntSort())
    pid, slot, dex, p, to = z.Ints("program_id at_slot dex_key leaver recipient")
    owner, mint, vault = r(p,40), r(dex,8), r(dex,40)
    free, locked, flag = r(p,104), r(p,112), r(p,4)
    held, receipt = r(vault,64), r(to,64)
    d, word, roles = payment(pid,slot,dex,p,owner,to,mint,vault,val(TOKEN))
    names = ("dex","portfolio","owner","destination","mint","vault")
    require(tuple(w.meta)==names and len(d.sg)==1 and len(d.metas)==len(names)+1,
            "withdrawal account order")
    accounts = dict(zip(names,(k for k,_ in d.metas[:-1]),strict=True))
    # Bind *all* source inputs to one read function. In particular,
    # the owner's key is decoded from this portfolio, not supplied by
    # the verifier as an independent authorized principal.
    args = [(w.ix[0,1],val(d.data[0])),(w.ix[1,8],word),(w.clock,d.slot),
            (w.signed,d.sg[0]==accounts["owner"])]
    for name,k in accounts.items():
        args.extend(((w.meta[name]["key"],k),(w.meta[name]["lamports"],r(k,SOL))))
    widths = []
    for (name,offset,n),symbol in w.before.items():
        x = r(accounts[name],offset)
        widths.append(fits(x,n))
        args.append((symbol,x))
    def read(expr):
        return instance(expr,args)
    def row(i):
        return r(p,i)%256
    empty = z.And(*(row(i)==0 for i in ROWS))
    flat = z.And(*(z.Or(row(i)==0,r(p,i)/256%256==0) for i in ROWS))
    check("positions empty implies NoOpenPosition",empty,flat)
    check("SumsExact at all flat or absent rows",
          z.And(flat,read(sums_exact(w))),read(zero_balances(w)))
    # There is no successful lookup, market, product cut, or fresh
    # register constraint in the premises. A flat row may carry a gain.
    scan = []
    for base in ROWS:
        cells = [(leg.row[0],row(base)),(leg.row[1],r(p,base)/256%256)]
        cells += [(leg.row[i],r(p,base+i)) for i in (48,56,72,80,88)]
        scan.append(instance(z.And(leg.ok,z.Not(leg.look)),cells+[(w.clock,d.slot)]))
    check("generated scan skips every lookup",flat,*scan)

    # Use the list head and tail as the distinct selection of VaultCovers.
    # At a single close the selection has no tail. Positive lamports on
    # present records are the liveness consequence of Reached.
    total, owed, same = z.Ints("tail_free tail_owed tail_to_this_recipient")
    typed = z.And(keys(pid,dex,p,to),words(slot,held),*widths,
            *(words(r(k,SOL)) for k in accounts.values()),
            *(z.Implies(r(k,SIZE)>0,r(k,SOL)>0) for k in (dex,p)))
    well = z.And(typed,exchange(r,pid,dex),r(p,PROGRAM)==pid,r(p,SIZE)==904,
            r(p,0)==PFLO,r(p,8)==dex)
    sane = z.And(read(sums_exact(w)),flat)
    covered = z.And(0<=same,same<=total,total<=owed,free+locked+owed<=held)
    can = z.And(receive(r,dex,p,to),words(receipt),receipt+free+same<=MAX)
    common = z.And(well,sane,covered)
    submit = z.And(common,can)
    release_inputs(r,pid,dex,p,to,typed,read(sums_exact(w)),covered,empty,submit)
    check("7 has valid inputs and is funded",submit,roles,word==MAX,
          read(z.And(*w.domain)),free<=held,receipt+free<=MAX,
          read(w.ok),read(z.And(*w.effects.values())),read(w.qty)==free)

    # The SPL transfer mutates just the two amount lanes. The generated
    # program names the other two stores. Re-read all four from the
    # overlay, which is also the input to 19 and to the next withdrawal.
    require(w.written=={FLAG,("portfolio",104,8)},"unexpected withdrawal writes")
    amount = read(w.qty)
    writes = [(accounts[name],o,read(w.after[name,o,n])) for name,o,n in sorted(w.written)]
    writes.extend(((vault,64,held-amount),(to,64,receipt+amount)))
    sent = store(r,writes)
    check("7 record and transfer poststate",submit,
          *(sent(accounts[name],o)==read(expr) for (name,o,n),expr in w.after.items()),
          sent(vault,64)+free==held,sent(to,64)==receipt+free,
          words(sent(vault,64),sent(to,64)),sent(p,4)==0,sent(p,104)==0)

    # Compare with the checked Rootbit contracts before projecting just
    # the balances. No guard of a native program is supplied as a fact.
    debit = native("withdraw_margin",p,
        dict(tag=d.data[0],request=word,signature=z.If(read(w.signed),1,0),
             dex_rent=r(dex,SOL),portfolio_rent=r(p,SOL),destination_rent=r(to,SOL),
             vault_rent=r(vault,SOL),dex_marker=r(dex,0),portfolio_marker=r(p,0),
             exchange=accounts["dex"],portfolio_dex=r(p,8),trader=r(p,40),
             quote=r(dex,8),mint=accounts["mint"],reserve=r(dex,40),
             vault_address=accounts["vault"]),
        dict(capital=free,locked=locked,initial=r(p,128),bankrupt=flag,
             vault=held,received=receipt),("authority",d.sg[0]))
    check("7 source and withdraw_margin agree",submit,
          debit.admit,debit.capital==sent(p,104),debit.bankrupt==sent(p,4),
          debit.locked==sent(p,112),debit.initial==sent(p,128),
          debit.vault==sent(vault,64),debit.received==sent(to,64))
    ask = free!=0
    step = z.And(common,z.Implies(ask,can))
    def post(k,at):
        return z.simplify(z.If(ask,sent(k,at),r(k,at)))
    batch = native("leave_batch",p,dict(amount=word,tail_due=total,same_due=same),
        dict(capital=free,locked=locked,vault=held,received=receipt,bankrupt=flag),
        ("authority",d.sg[0]))
    check("positive head of asking",z.And(step,ask),batch.admit,
          batch.capital==post(p,104),batch.locked==post(p,112),batch.bankrupt==post(p,4),
          batch.received==post(to,64),batch.vault==post(vault,64))
    keep = native("sane_history_vault",vault,
        dict(next_tokens=post(vault,64),next_sol=post(vault,SOL),next_state=post(vault,108),
             prior_written=free+locked,next_written=post(p,104)+post(p,112),included=0),
        dict(tokens=held,sol=r(vault,SOL),state=r(vault,108),selected=owed))
    check("VaultCovers supplies the whole remaining tail",step,keep.admit,
          keep.tokens==post(vault,64),keep.selected==owed,owed<=post(vault,64),
          post(vault,64)+free==held,exchange(post,pid,dex))

    # Pointwise induction for the remaining leavers. The next owner may
    # even be the previous destination. No inter-call distinctness beyond
    # the portfolio list is used. Account sizes distinguish token records.
    q, dest, k, off = z.Ints("next_portfolio next_destination watched_key watched_offset")
    tail = z.And(step,q!=p,r(q,SIZE)==904)
    check("all lanes of every unvisited or already visited portfolio",tail,
          post(q,off)==r(q,off),post(r(q,40),SOL)==r(r(q,40),SOL))
    check("exact portfolio and account frames",step,
          post(p,104)+post(p,112)==0,post(p,104)==0,
          post(p,4)==z.If(free==0,flag,0),
          z.Implies(z.And(off!=4,off!=104),post(p,off)==r(p,off)),
          z.Implies(z.And(k!=p,k!=vault,z.Or(z.Not(ask),k!=to)),post(k,off)==r(k,off)),
          z.Implies(z.Not(ask),post(k,off)==r(k,off)))
    # Split paidTo for any receiver in the remaining asking list.
    # In particular if to == dest the amount already credited is
    # included when checking capacity for the *next* transfer.
    due = z.Int("tail_to_next_destination")
    credit = z.If(z.And(ask,dest==to),free,0)
    recv = z.And(tail,keys(q,dest),receive(r,dex,q,dest),words(r(dest,64)),
                 0<=due,due<=total,r(dest,64)+credit+due<=MAX)
    check("CanReceive and exact remaining room",recv,receive(post,dex,q,dest),
          post(dest,64)==r(dest,64)+credit,post(dest,64)+due<=MAX,
          words(post(dest,64)),post(dest,SOL)==r(dest,SOL))
    # All valid token destinations are distinct from the vault. Their
    # balances fold directly over the mapped free values, even if two
    # consecutive leavers name one destination.
    hit = k==to
    cell = native("exit_history_leave",p,dict(same=z.If(hit,1,0)),
          dict(cash=free,flag=flag,vault=held,watched=r(k,64),calls=0))
    watch = z.And(step,k!=vault,r(k,SIZE)==165,words(r(k,64)))
    here = z.If(z.And(ask,hit),free,0)
    check("credit of an arbitrary recipient and exact call count",watch,
          cell.admit,cell.calls==z.If(ask,1,0),cell.cash==post(p,104),cell.flag==post(p,4),
          cell.vault==post(vault,64),cell.watched==post(k,64),post(k,64)==r(k,64)+here)
    out, funded = z.Ints("tokens_after_tail vault_after_tail")
    check("Leave.step plus suffix has the required two sums",
          z.And(watch,0<=due,due<=total,out==post(k,64)+due,
                funded+total==post(vault,64)),
          out==r(k,64)+here+due,funded+total+free==held)

    # AlwaysCanClose submits ALL even when asking would omit this
    # portfolio. The second call gets exactly the first call's poststate.
    require(c.roles==[("portfolio",("mut","owned"),904),("beneficiary",("signer","mut"),0)]
            and c.size==1 and not c.written and not c.public
            and (c.debit,c.credit,c.refs[c.authority])==
                ("portfolio","beneficiary",("portfolio",40,32))
            and set(c.bytes)=={("portfolio",o) for o in ROWS},
            "unexpected close instruction")
    x = instruction(19,d.pid,d.slot,p=p,owner=owner)
    require(len(x.sg)==1 and len(x.data)==1 and tuple(b for _,b in x.metas)==(True,True),
            "owner transaction")
    rent, refund = r(p,SOL), r(owner,SOL)
    single = z.And(well,read(sums_exact(w)),empty,free+locked<=held,
                   receive(r,dex,p,to),words(receipt),receipt+free<=MAX,rent+refund<=MAX)
    # Discharge the specialization of the preceding generic withdrawal
    # without smuggling in a condition on the caller's free balance.
    check("empty positions fund ALL with no tail",single,
          instance(submit,[(t,val(0)) for t in (total,same,owed)]))
    src, dst = (k for k,_ in x.metas)
    bind = [(c.ix[0,1],val(x.data[0])),(c.clock,x.slot)]
    bind.extend((symbol,sent(src,o)) for (_,o,n),symbol in c.before.items())
    bind.extend((symbol,sent(src,o)%256) for (_,o),symbol in c.bytes.items())
    for name,k in ((c.debit,src),(c.credit,dst)):
        bind.extend(((c.meta[name]["key"],k),(c.meta[name]["lamports"],sent(k,SOL))))
    credit_after = instance(c.credit_after,bind)
    check("generated close over the immediately preceding ALL",single,
          x.pid==d.pid,x.slot==d.slot,x.sg[0]==d.sg[0],x.sg[0]==dst,
          sent(src,SIZE)==904,sent(src,PROGRAM)==pid,
          instance(z.And(*c.domain,c.ok),bind),credit_after==refund+rent)
    close = native("close_rent",dst,
        dict(source_key=src,rent=sent(src,SOL),record_marker=sent(src,0),
             recipient=sent(src,40),capital=sent(src,104),locked=sent(src,112),
             maintenance=sent(src,120),initial=sent(src,128),
             **{"active"+str(i):sent(src,o)%256 for i,o in enumerate(ROWS)}),
        dict(refund=sent(dst,SOL)),("balances",x.sg[0]))
    transaction = native("exit_history_close",p,dict(word=word),
        dict(cash=free,tokens=receipt,vault=held,rent=rent,owner_sol=refund),
        ("signer_key",d.sg[0]))
    owner_close = native("always_can_close",p,dict(amount=word),
        dict(capital=free,received=receipt,vault=held,rent=rent,refund=refund),
        ("beneficiary",d.sg[0]))
    # Terminal close clears rent and data on its source and adds the
    # checked credit to its beneficiary. All other accounts are framed.
    def closed(key,at):
        return z.If(z.And(key==src,z.Or(at==SOL,at>=0)),0,
                    z.If(z.And(key==dst,at==SOL),credit_after,sent(key,at)))
    check("owner transaction agrees on every observed result",single,
          close.admit,transaction.admit,owner_close.admit,
          transaction.owner_sol==closed(owner,SOL),owner_close.refund==closed(owner,SOL),
          close.refund==closed(owner,SOL),closed(owner,SOL)==refund+rent,
          transaction.rent==closed(p,SOL),owner_close.rent==closed(p,SOL),closed(p,SOL)==0,
          z.Implies(z.And(0<=off,off<904),closed(p,off)==0),
          transaction.cash==sent(p,104),owner_close.capital==sent(p,104),
          transaction.vault==closed(vault,64),owner_close.vault==closed(vault,64),
          transaction.tokens==closed(to,64),owner_close.received==closed(to,64),
          closed(to,64)==receipt+free)


def verify(project,history):
    native = Native(project,history)
    specs = {}
    for label in ("sane_history","exit_history","withdraw","counts","exit_join"):
        report = json.loads((project/("current-"+label+".json")).read_bytes())
        hashes = report["source_sha256"]
        if label=="withdraw":
            require(hashes==native.hashes["7"],"withdrawal source changed")
        else:
            require(all(hashes[k]==v for k,v in native.hashes.items()),"Exit source changed")
        for spec in report["contracts"]:
            file = spec["file"]
            require(spec["verification"]["status"]=="proved" and
                    spec["verification"]["accepting_paths"],"unproved "+file)
            native.checked[file] = label,spec["sha256"]
            specs[file] = spec
    lists()
    joined = json.loads((project/"current-exit_join.json").read_bytes())
    require(joined["source_sha256"]==native.hashes,"Exit quotient binding")
    unsigned_sources(project,history,native)
    owner_calls(project,native)
    return dict(scope=__doc__,targets=["Exit.NobodyStuckEver","Exit.EverybodyCanLeave","Exit.AlwaysCanClose",
                "Exit.EverybodyLeavesADeadMarket","Exit.EverybodyLeavesTheDex"],
                contracts=[s for f,s in specs.items() if f in native.used],
                source_sha256=native.hashes,uses=native.used,
                history_proved=False,formal_equivalence=False)
