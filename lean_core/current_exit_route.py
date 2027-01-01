"""Exit.EverybodyLeavesTheDex and EverybodyLeavesADeadMarket, in phase order.

Use the emitted 10/12 gate and booking, 13 row, 16 resolution, 17 claim
and 7 ALL withdrawal. Process one holder at a time. No fixed number of
markets or holders and no word-size bound on a sum of historical losses.
The eight slots are the ABI bound. The DEX proof visits its holders once,
not once per market. The distinct-destination case is not required.

These are inductive handoffs over the decoded records. They use Sane,
ExactCounts, VaultCovers, NoGainCut only for the price guarantee, stable
keys and slots, the loader and checked quotient premises and the local
success and frame rules of the corresponding visits. They do not produce
a proof of EntryStep for a raw transaction, or derive Reached.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_exit import sums_exact
from current_release import clear_state, claim_state
from current_resolve import Resolve
from current_trading import observe
from current_withdraw import instantiate
from source_claim import P, M as RES
from source_lookup import parse as withdrawal
from source_walk import decision, parse
from source_walk_close import Fragment

ZERO = z.IntVal(0)
ONE = z.IntVal(1)


def positive(x):
    return z.If(x>0,x,0)


def route(project,sources):
    # First pass of 10 and 12 gives the same gross and saturated debt.
    guards = {}
    for tag in (10,12):
        lines,tail = parse(sources[tag],tag,count_closes=tag==12)
        inputs,ok,_,gross,due = decision(tag,lines,count_closes=tag==12)
        guards[tag] = ok
    prefix = z.And(inputs,gross<MAX)
    chosen = z.If(due>gross,12,10)
    prove("Exit one selected walk under strict vault bound",prefix,
          z.And(z.If(chosen==10,guards[10],guards[12]),
                (least(due,MAX)>gross)==(due>gross)))

    # A position is either absent, already flat or still sided after
    # that walk. No member of the second class consumes a ClearPosition.
    slot,occ,side,gain = z.Ints("physical_slot occupied side gain")
    layout = z.And(prefix,words(slot,occ,side,gain),occ<256,side<=2,slot<8,
                   z.Implies(occ==0,z.And(side==0,gain==0)),
                   z.Implies(z.And(occ!=0,side==0),gain>0))
    row = 136+96*slot
    wire = z.If(gain>0,17+slot*256,0)
    prove("Exit retained claims address the same physical row",layout,z.And(
        row>=136,row+96<=904,z.Implies(gain>0,z.And(wire%256==17,wire/256==slot)),
        z.Implies(occ!=0,z.Or(side>0,gain>0))))
    proof = observe(project,"exit_route",3,
            dict(gross=gross,debt=least(due,MAX),occupied=occ,side=side,gain=gain,slot=slot),
            {},dict(walk=chosen,clear=z.If(side!=0,13,0),claim=z.If(gain>0,17,0),wire=wire),
            layout,"Exit walk then clear and claim")

    p,c,domain,effects = clear_state(sources[13])
    # Reuse the exact generated step on an arbitrary surviving row.
    original = p.original
    header = p.row[0]
    ready = z.And(domain,c["status"]==1)
    prove("Exit 13 hands off the physical claim or zero row",ready,
        z.And(effects,header/256%256==0,(header%256!=0)==(original[64]>0),
              *(p.row[k]==0 for k in (48,72,80,88)),p.row[64]==original[64],
              *(z.Implies(original[64]>0,p.row[k]==original[k]) for k in (8,16,24,32,40)),
              p.after[P,104,8]+p.after[P,112,8]==p.before[P,104,8]+p.before[P,112,8]))
    # A supported set of distinct live markets has one such transition
    # at most per row. Removing a row must not shift the other indices.
    other = z.Int("another_slot")
    prove("Exit row write keeps every other index",z.And(layout,words(other),other<8,slot!=other),
          z.Or(row+96<=136+96*other,136+96*(other+1)<=row))
    return proof


def booking(project,tag,source):
    lines = [""]+[s.strip().replace("look_","") for s in source.splitlines()]
    base = 685 if tag==10 else 681
    require(lines[47:627]==lines[base:base+580],"Exit different visits")
    old,owed,rise,fall,lock,tail = z.Ints("position_gain market_due rise fall lock future_rises")
    body = Fragment(lines[216:282]+lines[308:332],
                    {49:rise,65:fall,4:old,34:owed,5:lock})
    # Use the no-cut headroom for THIS market only. The positive part
    # of the NEXT result is not funded by a presumed loss.
    inputs = z.And(words(old,owed,rise,fall,lock),old<=owed,z.Or(rise==0,fall==0))
    uncut = z.And(inputs,tail>=0,owed+rise+tail<=MAX)
    net = positive(old+rise-fall)
    label = "Exit "+str(tag)
    prove(label+" price and suffix",uncut,z.And(body.ok,*body.flags,
          body[86]==net,body[78]==owed-old+net,body[78]+tail<=MAX))
    # If the cap binds, the release still works. Only the uncapped
    # payment lower bound is conditional on NoGainCut.
    prove(label+" release despite cap",inputs,z.And(body.ok,*body.flags,
          body[86]<=body[78],body[78]-body[86]==owed-old))
    require(lines[498]=="let calc133:u128 = u128(calc132) * u128(calc22) / u128(10000)",
            "Exit lending cap site")
    pool,cross,lent,cap = z.Ints("pool cross lent cap")
    payout = Fragment(lines[476:498]+["let calc133:u128 = ceiling"]+lines[499:621],
            {81:cross,83:pool,84:lent,86:body[86],78:body[78],23:ZERO,"ceiling":cap})
    full = z.And(inputs,words(pool,cross,lent,cap),pool+cross<MAX)
    prove(label+" winding market defers the whole gain",full,z.And(
        payout.ok,*payout.flags,payout[156]==0,payout[159]==body[86],
        payout[155]==body[78],payout[157]==pool))
    start = z.And(full,uncut)
    return observe(project,"exit_pending",3,dict(rise=rise,fall=fall),
             dict(owed=owed,pending=rise+tail,gain=old),
             dict(owed=payout[155],pending=tail,gain=payout[159]),
             start,label+" NoGainCut suffix")


def resolve(source):
    # At a fixed market the prefix contains precisely the already
    # visited holders. Unprocessed held amounts stay in the remainder.
    old,now,tail,kept,booked,head,next_gain = z.Ints(
        "old_due current_due rest_kept prior_kept prior_booked head next_gain")
    def inv(left,removed,added,current):
        return z.And(left>=0,removed>=0,added>=0,old==left+removed,current==left+added)
    prove("Exit market untouched prefix",words(old),inv(old,0,0,old))
    step = z.And(inv(tail+head,kept,booked,now),words(now,head,next_gain),tail>=0)
    prove("Exit owedThen advance over the same holder",
          step,inv(tail,kept+head,booked+next_gain,now-head+next_gain))
    # Holders contains every position. By ExactCounts the unvisited
    # suffix at the end contributes zero even if some holders had none.
    p = Resolve(source)
    f = p.before
    m = lambda i:f["market",i,8]
    out = lambda i:p.after["market",i,8]
    start = z.Int("pool_before_wind")
    dom = z.And(*p.domain,p.count==1,p.ix_len==1,p.ix[0,1]==16,
                p.length==472,p.writable,p.owned,p.meta["market"]["lamports"]>0,
                f["market",0,4]==int.from_bytes(b"MKTP","little"),
                f["market",4,1]==1,m(456)<p.clock,m(352)==0,m(336)==0,m(344)==0,
                m(320)<=m(336),m(328)<=m(344),m(360)+m(368)+m(392)+m(400)<MAX,
                0<=start,start<=m(360),inv(0,kept,booked,m(376)))
    owed = positive(old+booked-kept)
    prove("Exit owedThen at resolution from gains of all holders",dom,z.And(
           p.ok,out(416)==owed,least(start,owed)<=out(408),out(408)<=out(416),
           p.after["market",4,1]==2))


def credit(project,source):
    p,read,domain,effects,share = claim_state(source)
    # For each p retain a lower bound after paying its own losses.
    # Carry an arbitrary mathematical loss, including a loss > 2^64.
    first,loss,cash,locked,paid = z.Ints("old_money all_losses cash locked paid_so_far")
    floor = positive(first-loss)
    prove("Exit after clearing all rows",z.And(words(first,cash,locked),
          loss>=0,first<=cash+locked+loss,cash+locked<=MAX),
          z.And(words(floor),floor<=cash+locked))
    cap = p.before[P,104,8]
    after = read(p.after[P,104,8])
    valid = z.And(domain,words(first),loss>=0,paid>=0,floor+paid<=cap)
    m = lambda record,i:read(record[RES,i,8])
    prove("Exit claim preserves ratio and cumulative payment",valid,z.And(
        effects,after==cap+share,first+paid+share<=after+loss,floor+paid+share<=after,
        *(m(p.after,i)==m(p.before,i) for i in (408,416)),
        *(read(v)==0 for k,v in p.clear)))
    # The next row is the same index in the post-state. Nonmembers of
    # this market have zero gain there and do not need a claim.
    return observe(project,"exit_floor",3,dict(share=share),
        dict(credit=floor+paid,cash=cap),dict(credit=floor+paid+share,cash=after),
        valid,"Exit paid share on top of surviving cash")


def leave(source):
    p,leg = withdrawal(source,current=True,withdraw_all=True)
    domains,oks,_,_,_,_ = zip(*(instantiate(p,leg,i) for i in range(8)))
    cap = p.before[P,104,8]
    # Fix one recipient, possibly shared by other holders. The later
    # payments are a suffix of asking at the SAME post-claim snapshot.
    vault,balance,initial,total,due,remaining,more,prior = z.Ints(
        "vault balance initial total due remaining other_due prior")
    first,loss,earned = z.Ints("before_release loss_now gains_paid")
    accounting = z.And(words(initial,total,vault,balance),initial+total<=MAX,
          0<=more,more<=remaining,remaining+cap<=vault,prior>=0,prior+vault<=total,
          balance==initial+prior,due==prior+cap+more,words(first),loss>=0,
          earned>=0,first+earned<=cap+loss)
    rows = z.And(*(p.before[P,136+96*i,8]%256==0 for i in range(8)))
    valid = z.And(*p.domain,*domains,accounting,cap>0,rows,sums_exact(p),p.basic,p.ix[1,8]==MAX)
    step = z.And(p.ok,*oks,*p.effects.values(),p.qty==cap,p.after[P,104,8]==0,
              p.after[P,112,8]==0,first+earned<=p.qty+loss,
              balance+p.qty+more==initial+due,words(balance+p.qty),vault-p.qty>=remaining)
    prove("Exit group withdrawal at the post-claim balance",valid,step)
    prove("Exit last payment to repeated recipient",z.And(valid,prior>0,more==0),
          z.And(step,balance+p.qty==initial+due))
    prove("Exit zero ignored when filtering asking",z.And(accounting,cap==0,words(cap)),
          z.And(balance+more==initial+due,first+earned<=loss))


def budget():
    # Count an arbitrary prefix of the wind and resolution passes and
    # carry the bound through the two holder passes. Only op 7 is signed.
    wind,resolve,markets,claims,clears,walks,holders = z.Ints(
        "wind resolve markets claims clears walks holders")
    pending = z.Int("remaining_claims")
    def inv(n,c,w,k,p):
        return z.And(n>=0,c>=0,k>=0,w>=0,p>=0,w<=n,c<=8*n,k+p<=8*n)
    prove("Exit holder budget empty",z.BoolVal(True),
          inv(ZERO,ZERO,ZERO,ZERO,ZERO))
    prior = inv(holders,clears,walks,claims,pending)
    side,flat = z.Ints("clear_visits flat_after_clear")
    prove("Exit one walk per holder across all markets",
          z.And(prior,0<=side,side<=8,0<=flat,flat<=8),
          inv(holders+1,clears+side,walks+1,claims,pending+flat))
    prove("Exit claims consume the remaining rows",z.And(prior,pending>0),
          inv(holders,clears,walks,claims+1,pending-1))
    total = wind+resolve+walks+clears+claims
    done = z.And(prior,pending==0,0<=wind,wind<=markets,0<=resolve,resolve<=markets)
    prove("Exit Unsigned DEX bound",done,total<=2*markets+18*holders)
    prove("Exit Unsigned single market bound",z.And(done,markets==1,
          clears<=holders,claims<=holders),z.And(wind<=1,total<=2+3*holders))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,"Exit build")
    bodies,refs = {},{}
    for tag in (7,10,12,13,14,16,17):
        key = str(tag)
        row = rows[key]
        raw = (project/row["output"]).read_bytes()
        frame = history["selectors"][key]
        digest = sha256(raw).hexdigest()
        require(row["generated"] and digest==build["bindings"][key]["source"]==
                frame["source_sha256"]==row["source_sha256"],"Exit phase "+key)
        bodies[tag] = raw.decode("ascii")
        if tag!=7:
            require("signer" not in bodies[tag] and not frame["external_calls"],
                    "unexpected authority "+key)
        refs[key] = digest
    from current_release import wind
    wind(bodies[14])
    proofs = [route(project,bodies)]
    for tag in (10,12):
        proofs.append(booking(project,tag,bodies[tag]))
    resolve(bodies[16])
    proofs.append(credit(project,bodies[17]))
    leave(bodies[7])
    budget()
    return dict(scope=__doc__,source_sha256=refs,contracts=proofs,
                targets=["Exit.EverybodyLeavesTheDex","Exit.EverybodyLeavesADeadMarket",
                         "Exit.NobodyStuckEver"],history_proved=False,formal_equivalence=False)
