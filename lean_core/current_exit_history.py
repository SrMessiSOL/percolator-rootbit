"""Exit witnesses over arbitrary finite lists of decoded accounts.

This fold reads the accepting conditions AND the updates from the pinned
Rootbit programs. Each constructor has a totality obligation on the data
at its head. No admission bit or accepted path is an input to an induction.
For an arbitrary watched address or row, prove the prefix/suffix equations
at the empty list, the current write and the exhausted suffix. Use the
actual owner, wire amount, slot, and physical market key across phases.
The same recipient may occur in any number of cells.

Scope: source-level record model. Use Reached consequences from the
invariant reports, exact product/quotient cuts, the walk's ordered visits
and writes, typed loads and disjoint records, the owner's signature,
monotone slots, the reported primitive, account and SPL transfer frames.
NoGainCut is conditional only on payout conclusions. These are inductive
obligations, not an implementation of Reached on raw transaction bytes,
Lean proof terms, a compiler proof or validation of the SVM.
"""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from types import SimpleNamespace

import z3 as z
from rb import ir
from rb.language import Program
from rb.verify import paths, verify as check

from backing_invariants import MAX, least, prove, require, words
from current_exit_path import TARGETS
from current_records import MKTP, PFLO
from current_trading import observe
from current_walk_call import bit
from rootbit_observations import observations
from source_market import fits
from source_walk import excess

Z = z.IntVal(0)
ALL = z.IntVal(MAX)
UNSIGNED = (10,12,13,14,16,17)


def val(v):
    return z.IntVal(v) if type(v) is int else v


def keys(*ks):
    return z.And(*(fits(k,32) for k in ks))


class Native:
    """Turn a checked program into a guard and deterministic field terms.

    Only accepting paths define outputs. The default branch of an ite is
    unusable without the separately proved disjunction. This avoids putting
    an existential successful execution in the premise of an exit step.
    """
    def __init__(self,project,history):
        self.project = project
        self.checked,self.programs,self.used = {},{},{}
        rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
        self.hashes = {}
        for tag in (*UNSIGNED,7,19):
            k = str(tag)
            item = history["selectors"][k]
            digest = sha256((project/rows[k]["output"]).read_bytes()).hexdigest()
            require(rows[k]["generated"] and digest==rows[k]["source_sha256"]==
                    item["source_sha256"],"Exit source "+k)
            if tag in UNSIGNED:
                require(not item["external_calls"] and not item["closed"] and
                        not item["dex_write_ranges"],"Exit unsigned frame "+k)
            self.hashes[k] = digest

        def use(label,contract):
            require(contract["verification"]["status"]=="proved" and
                    contract["verification"]["accepting_paths"],"unproved "+label)
            self.checked[contract["file"]] = label,contract["sha256"]

        def report(label):
            return json.loads((project/("current-"+label+".json")).read_bytes())
        # Bind the preceding arbitrary-history and exact-count projections
        # to the very same generated records as these constructors.
        reached = report("reached")
        require(all(reached["source_sha256"][key]==digest
                    for key,digest in self.hashes.items()),"Exit history mismatch")
        require(reached["relations"] and reached["contracts"] and
                all(x["verification"]["status"]=="proved" for x in reached["contracts"]),
                "Exit missing record induction")
        source = report("source")["checks"]
        exit7 = source["current_exit"]
        require(all(exit7["source_sha256"][k]==self.hashes[k] for k in ("7","19")),
                "changed owner close")
        use("current_exit",exit7["contract"])
        for key in ("14","19"):
            r = source["current_records"]["selectors"][key]
            require(r["source_sha256"]==self.hashes[key],"changed record "+key)
            use("current_records",r["contract"])
        for label in ("lifetime","walk_call","walk_total","release","exit_route","exit_path",
                      "exit_paid","leavers"):
            r = report(label)
            for c in r["contracts"]:
                use(label,c)
            for key,digest in self.hashes.items():
                if isinstance(r.get("source_sha256"),dict) and key in r["source_sha256"]:
                    require(r["source_sha256"][key]==digest,"Exit changed "+label)
        for k in ("10","12"):
            item = report("walk_call")["selectors"][k]
            require(item["source_sha256"]==self.hashes[k] and item["composition"][
                    "conditional_admission_both_ways"],"missing two-pass proof "+k)
        require(report("leavers")["source_sha256"]==self.hashes["7"],"changed leavers")

    def __call__(self,name,account,args,before,signer=None):
        file = name+".root"
        if file not in self.programs:
            raw = (self.project/file).read_bytes()
            report,digest = self.checked[file]
            require(raw==Path(__file__).with_name(file).read_bytes() and
                    sha256(raw).hexdigest()==digest,"Exit stale "+file)
            program = Program(ir.encode(raw.decode("utf8")))
            require(check(program)["status"]=="proved","Exit native "+file)
            self.used[file] = dict(report=report,sha256=digest)
            self.programs[file] = program,list(paths(program))
        program,alternatives = self.programs[file]
        args = {**args, "balances.key":account,
                **{"balances."+k:v for k,v in before.items()}}
        signed = set()
        if signer is not None:
            role,key = signer
            signed.add(role)
            if role!="balances":
                args[role+".key"] = key
            else:
                require(z.eq(key,account),"Exit rent recipient")
        require({k for k,v in program.accounts.items() if "signer" in v.flags}==signed,
                "Exit signer "+name)
        out = {k:Z for k in program.accounts["balances"].fields}
        require(before.keys()==out.keys(),"Exit incomplete initial fields "+name)
        guards = []
        for s in alternatives:
            require(args.keys()<=s.initial.keys() and
                    all(k.endswith(".owner") for k in s.initial.keys()-args.keys()),
                    "Exit incomplete invocation "+name)
            # Owners are unused metadata on these observation records.
            terms = [(v,val(args.get(k,Z))) for k,v in s.initial.items()]
            def sub(expr):
                return z.simplify(z.substitute(expr,*terms))
            active = sub(z.And(*s.conditions))
            guards.append(active)
            for k in out:
                out[k] = z.simplify(z.If(active,sub(s.env["balances."+k]),out[k]))
        return SimpleNamespace(admit=z.simplify(z.Or(*guards)),**out)


@dataclass(frozen=True)
class Attempt:
    pid: object
    slot: object
    data: tuple
    metas: tuple
    sg: tuple

    def unsigned(self,tag):
        require(tag in UNSIGNED and not self.sg and len(self.data)==1+int(tag==17),
                "Exit unsigned attempt")
        return z.And(self.data[0]==tag,words(self.slot),keys(self.pid),
                     *(fits(val(x),1) for x in self.data))


def instruction(tag,pid,clock,*,dex=None,p=None,m=None,markets=(),position=None,
                destination=None,owner=None,mint=None,vault=None,token=None):
    # Construct the exact audit order, including readonly roles. The
    # market suffix of a walk is supplied in increasing market-id order.
    data,sg = (tag,),()
    if tag in (10,12):
        metas = ((dex,False),(p,True))+tuple((k,True) for k in markets)
    elif tag in (14,16):
        metas = ((m,True),)
    elif tag in (13,17):
        metas = ((m,True),(p,True))
        if tag==17:
            data = (17,position)
    elif tag==7:
        data = (7,)+(255,)*8
        metas = ((dex,False),(p,True),(owner,False),(destination,True),
                 (mint,False),(vault,True),(token,False))
        sg = (owner,)
    else:
        require(tag==19,"Exit unknown operation")
        metas,sg = ((p,True),(owner,True)),(owner,)
    require(all(k is not None for k,_ in metas),"Exit missing account")
    return Attempt(pid,clock,data,metas,sg)


def constructor(label,d,domain,selected,guard,changes):
    """One list constructor. Never use the guard as an extra premise.

    The head comes from a particular native call below. The tail is an
    arbitrary previously certified list at the same pid and slot. Check
    the extension at the new index and at any older index. An absent head
    leaves every component unchanged and creates no signer requirement.
    """
    tag = d.data[0]
    unsigned = tag in UNSIGNED
    require(len(d.sg)==int(not unsigned),"Exit signature count")
    if unsigned:
        shape = d.unsigned(tag)
    else:
        shape = z.And(keys(d.pid,*d.sg),words(d.slot),
                      *(fits(val(x),1) for x in d.data))
    disjoint = z.And(*(z.Or(k!=h,off!=other)
                       for j,(k,off,_,_) in enumerate(changes)
                       for h,other,_,_ in changes[:j]))
    prove("Exit "+label+" constructed attempt",z.And(domain,selected),
          z.And(shape,guard,disjoint))
    # Project an arbitrary column of the trace. Appending at length n
    # stores the very instruction just checked. Base length is zero.
    n,i = z.Ints("length previous_index")
    length = n+bit(selected)
    wire = sum(val(v)*256**j for j,v in enumerate(d.data))
    fields = [d.pid,d.slot,wire,len(d.data),len(d.sg),*d.sg]
    fields.append(len(d.metas))
    for key,writable in d.metas:
        fields.extend((key,int(writable)))
    # For each changed record lane append both endpoints of this
    # specific operation. Offset -1 denotes lamports. The trace
    # boundary at length n is the state supplying the next invocation.
    require(changes,"missing state change")
    for key,offset,before,after in changes:
        require(any(w and z.eq(k,key) for k,w in d.metas),"write without writable meta")
        fields.extend((key,offset,before,after))
    conditions = []
    for j,value in enumerate(fields):
        x = val(value)
        table = z.Array("prior_calls_"+str(j),z.IntSort(),z.IntSort())
        updated = z.If(selected,z.Store(table,n,x),table)
        conditions.extend([z.Implies(i<n,updated[i]==table[i]),
           z.Implies(selected,z.And(updated[n]==x,length==n+1)),
           z.Implies(z.Not(selected),z.And(updated[i]==table[i],length==n))])
    prove("Exit "+label+" extends actual call list",z.And(n>=0,i>=0),
          z.And(*conditions),"QF_AUFLIA")
    # One arbitrary observed key and lane. Append the exact native
    # writes above, retain bystander accounts, and advance only
    # for a submitted instruction. No fresh next-state input is used.
    watch,lane = z.Ints("account_key offset")
    snapshots = z.Array("state_at_boundary",z.IntSort(),z.IntSort())
    start = snapshots[n]
    end = start
    reads = []
    observed = []
    for key,offset,before,after in changes:
        hit = z.And(key==watch,lane==offset)
        observed.append(hit)
        reads.append(z.Implies(hit,start==before))
        end = z.If(hit,after,end)
    updated = z.If(selected,z.Store(snapshots,n+1,end),snapshots)
    outside = z.And(*(watch!=k for k,w in d.metas if w))
    prove("Exit "+label+" same boundary for the next head",
        z.And(n>=0,0<=i,i<=n,z.Or(outside,*observed),*reads,
              z.Implies(selected,disjoint)),z.And(
            updated[i]==snapshots[i],updated[n]==start,
            updated[length]==z.If(selected,end,start),
            z.Implies(outside,updated[length]==start),
            *(z.Implies(z.And(watch==k,lane==off),z.And(updated[n]==v,
                  updated[length]==z.If(selected,new,v)))
              for k,off,v,new in changes)),"QF_AUFLIA")


def indexed_history():
    # An address in the modeled row map carries the whole portfolio key.
    # The other account fields use maps indexed by their own public keys.
    p,q,m,h,j,k = z.Ints("portfolio sibling market other position slot")
    hit = z.And(p==q,j==k)
    addr,watch = 8*p+j,8*q+k
    base = z.And(keys(p,q,m,h),0<=j,j<8,0<=k,k<8)
    prove("Exit row address identity",base,(addr==watch)==hit)
    # Positions use an explicit active bit. In particular, the all-zero
    # *key* is never a sentinel for an empty row.
    ids,active,units,gains = [z.Array(s,z.IntSort(),z.IntSort())
                              for s in ("markets","occupied","units","gains")]
    gain = z.Int("survivor_gain")
    retain = bit(gain>0)
    prefix = z.And(base,words(gain),active[addr]!=0,ids[addr]==m)
    a = z.Store(active,addr,retain)
    u = z.Store(units,addr,Z)
    g = z.Store(gains,addr,gain)
    key = z.Store(ids,addr,z.If(gain>0,m,0))
    # No later holder or later market in the same portfolio can alter
    # this survivor. The untouched suffix is literal account data, not a
    # fresh witness supplied when processing it.
    prove("Exit bystanders and surviving claim",prefix,z.And(
        z.Implies(z.Not(hit),z.And(a[watch]==active[watch],u[watch]==units[watch],
                                 g[watch]==gains[watch],key[watch]==ids[watch])),
        z.Implies(z.And(hit,gain>0),z.And(a[watch]==1,key[watch]==m,
                                          u[watch]==0,g[watch]==gain)),
        z.Implies(z.And(hit,gain==0),a[watch]==0)),"QF_AUFLIA")
    # During the later claim schedule remove only this matched row.
    # The sibling may have a different market or a different owner.
    wiped = z.Store(a,addr,Z)
    prove("Exit 17 erases only the original physical row",
        z.And(prefix,gain>0),z.And(wiped[addr]==0,
        z.Implies(z.Or(p!=q,j!=k),wiped[watch]==active[watch])),"QF_AUFLIA")

    # Arbitrary unvisited portfolio and arbitrary recipient. Maintain
    # the original capital of every unvisited portfolio and the sum of
    # *all* prior credits to each token key, in any order.
    free,first,credited,balances = [z.Array(s,z.IntSort(),z.IntSort())
                     for s in ("cash","original_receipt","prior_credit","tokens")]
    ask = free[p]>0
    delta = z.If(m==h,free[p],0)
    paid = z.If(ask,z.Store(balances,m,balances[m]+free[p]),balances)
    sent = z.If(ask,z.Store(credited,m,credited[m]+free[p]),credited)
    cash = z.If(ask,z.Store(free,p,Z),free)
    ready = z.And(keys(p,q,m,h),words(free[p]),q!=p,
                  balances[h]==first[h]+credited[h])
    prove("Exit Leave account maps over any unvisited suffix",ready,z.And(
        cash[p]==0,cash[q]==free[q],paid[h]==first[h]+credited[h]+delta,
        paid[h]==first[h]+sent[h],
        z.Implies(m!=h,paid[h]==balances[h])),"QF_AUFLIA")


def prefixes():
    # One arbitrary market. The untouched suffix has 'raw' units and
    # 'gains' booked initially. The visited prefix has no raw units
    # and exactly 'added' outstanding. Specialize this induction to
    # the requested market, or to each member of the DEX market list.
    old,kept,added,left,due,raw,n = z.Ints("old kept added left due raw legs")
    # ExactCounts excludes the gain column. Only the Sane inequality
    # is available for it, even when every occupied row is listed.
    surplus = z.Int("unassigned")
    def inv(kept,added,left,due,raw,n):
        return z.And(kept>=0,added>=0,left>=0,raw>=0,n>=0,surplus>=0,
                     surplus+kept+left==old,due==surplus+left+added)
    prove("Exit empty holder prefix",z.And(words(old,raw,n),0<=left,left<=old,
          surplus==old-left),inv(0,0,left,old,raw,n))
    before,after,u = z.Ints("before after units")
    occupied = z.Bool("holds_market")
    head = z.And(words(before,after,u),z.Implies(z.Not(occupied),
                 z.And(before==0,after==0,u==0)))
    take = bit(u>0)
    step = z.And(head,inv(kept,added,left+before,due,raw+u,n+take),left>=0,raw>=0,n>=0)
    prove("Exit consume holder once including nonmembers",step,z.And(
          inv(kept+before,added+after,left,due-before+after,raw,n),
          z.Implies(z.Not(occupied),z.And(due-before+after==due,take==0))))
    # ExactCounts and the holder coverage predicate identify what
    # remains outside the list. No position implies no summand.
    done = inv(kept,added,0,due,0,0)
    prove("Exit no units at resolution and exact owedThen",done,
          z.And(kept<=old,due==old+added-kept,due==added+surplus))
    prove("Exit no holders and arbitrary initial gains",z.And(words(old),surplus==old),
          inv(0,0,0,old,0,0))
    # Count the two unsigned segments separately. Signed withdrawal
    # instructions do not consume this budget. One sorted walk covers
    # all markets of a holder. Targets can be absent in a DEX row.
    m,f,r,h,w,c,t = z.Ints("market_count wind resolve holders walks clears claims")
    count = lambda bound:z.And(m>=0,h>=0,0<=f,f<=m,0<=r,r<=m,0<=w,w<=h,
                                 0<=c,c<=bound*h,0<=t,t<=bound*h)
    active,pending = z.Ints("directions claims_after_clearing")
    for limit in (1,8):
        prove("Exit extend schedule "+str(limit),z.And(count(limit),
              0<=active,active<=limit,0<=pending,pending<=limit),
              z.And(c+active<=(h+1)*limit,t+pending<=(h+1)*limit,w+1<=h+1))
    total = f+r+w+c+t
    prove("Exit exact single market budget",z.And(count(1),m==1),
          z.And(f<=1,total<=2+3*h))
    prove("Exit exact DEX budget",count(8),z.And(f<=m,total<=2*m+18*h))
    prove("Exit stop reopening on exhausted buffer",count(1),w+c<=2*h)


def ordering(native):
    # Manufacture the walk permutation from the eight physical rows.
    # rank = number of occupied rows with strictly smaller market id.
    # Two arbitrary active rows with unequal ids have different ranks
    # since the smaller row itself contributes to the second rank.
    flags = z.IntVector("occupied",8)
    ids = z.IntVector("number",8)
    left,right = z.Ints("earlier later")
    size = z.Sum([bit(x!=0) for x in flags])
    rank = lambda ident:z.Sum([bit(z.And(a!=0,n<ident)) for a,n in zip(flags,ids)])
    hit = lambda ident:z.Or(*(z.And(a!=0,n==ident) for a,n in zip(flags,ids)))
    membership = z.And(*(fits(a,1) for a in flags),words(*ids,left,right))
    prove("Exit rank inside the exact occupied count",z.And(membership,hit(left)),
          z.And(0<=rank(left),rank(left)<size,size<=8))
    prove("Exit injective ordered rank",z.And(membership,hit(left),hit(right),left<right),
          rank(left)<rank(right))
    # Construct the actual account tuple, retaining each physical slot's
    # key. The Sane identifiers are positive and pairwise distinct on
    # occupied slots. An injection into exactly size bins is onto: each
    # row contributes once, and no bin can have two contributions.
    names = z.IntVector("physical_market",8)
    present = [a!=0 for a in flags]
    ranks = [rank(n) for n in ids]
    at = lambda i,j:z.And(present[i],ranks[i]==j)
    books = [z.Sum([z.If(at(i,j),names[i],0) for i in range(8)]) for j in range(8)]
    active = z.Bool("active")
    r = z.Int("rank")
    prove("Exit each active physical row contributes exactly once",
          z.Implies(active,z.And(r>=0,r<8)),
          z.Sum([bit(z.And(active,r==i)) for i in range(8)])==bit(active))
    hits = z.BoolVector("at_rank",8)
    only = z.And(*(z.Not(z.And(hits[i],hits[j])) for i in range(8) for j in range(i)))
    occupied = z.Sum([bit(h) for h in hits])
    prove("Exit one row per bin from distinct ranks",only,occupied<=1)
    bins = z.IntVector("population",8)
    length = z.Int("length")
    counts = z.And(0<=length,length<=8,z.Sum(bins)==length,
        *(z.And(0<=b,b<=bit(j<length)) for j,b in enumerate(bins)))
    prove("Exit no missing rank in the wire suffix",counts,
          z.And(*(b==bit(j<length) for j,b in enumerate(bins))))
    # At an arbitrary rank use the very same weighted selection as books.
    selected = z.Sum([z.If(h,n,0) for h,n in zip(hits,names)])
    prove("Exit inverse rank selects the physical market key",
          z.And(keys(*names),occupied==1),z.And(keys(selected),
          *(z.Implies(h,selected==n) for h,n in zip(hits,names))))
    # A finite injection between sets of equal cardinality covers all
    # ranks. Check the actual rootbit visit at an arbitrary selected rank.
    dex,p,m,j,prior,rent = z.Ints("dex portfolio market index previous rent")
    valid = z.And(keys(dex,p,m),0<=j,j<8,words(prior,left,rent),prior<left,rent>0)
    cursor = native("walk_call_visit",p,dict(exchange=dex,linked=dex,rent=rent,
         marker=MKTP,mid=left,selected=j,market_key=m,position_key=m),
         dict(previous=prior,offset=0))
    prove("Exit visit uses selected position and key",valid,z.And(
          cursor.admit,cursor.offset==96*j,cursor.previous==left))
    # A store at a smaller rank cannot change any other payload, or
    # move the row that will receive claim data [17, physical_slot].
    sibling,payload,new = z.Ints("sibling payload new")
    prove("Exit sorted pass preserves later physical addresses",
          z.And(valid,0<=sibling,sibling<8,sibling!=j,words(payload,new)),z.And(
          z.Or(cursor.offset+96<=96*sibling,96*(sibling+1)<=cursor.offset),
          z.If(cursor.offset==96*sibling,new,payload)==payload))
    sane = z.And(keys(*names),words(*ids),*(fits(a,1) for a in flags),
          *(z.Implies(present[i],ids[i]>0) for i in range(8)),
          *(z.Implies(z.And(present[i],present[j]),ids[i]!=ids[j])
            for i in range(8) for j in range(i)))
    return books,[bit(b) for b in present],sane


def walk(native):
    # Choose the gate from the saturated sum at *this* holder's turn.
    # Redistributed pools can make the gross different at a later turn.
    p,vault,gross,reserve,debt = z.Ints("p vault gross reserve debt")
    saturated = least(debt,MAX)
    dom = z.And(keys(p),words(vault,gross,reserve),debt>=0,gross+reserve<=vault,vault<MAX)
    pick = native("exit_route",p,dict(gross=gross,debt=saturated,
        occupied=0,side=0,gain=0,slot=0),dict(walk=0,clear=0,claim=0,wire=0))
    visit = native("walk_total_pass",p,dict(tag=pick.walk,vault=vault,residual=reserve,
        debt=saturated),dict(gross=gross,spare=0,remaining=0))
    gate = native("walk_call_gate",p,dict(tag=pick.walk),
        dict(free=gross,debt=saturated,spare=0,previous=0))
    # Construct all permissible suffix sizes, including the empty
    # portfolio. The order of the suffix comes from ordering(), not
    # the physical order of the positions. One tag consumes one slot.
    pid,slot,dex,rent,funds,capital = z.Ints("pid slot dex rent funds capital")
    books,flags,ordered = ordering(native)
    size = z.Sum(flags)
    # The same natural sums feed the gate and the final free balance
    # of current_walk_call.accounting. Empty suffix rows add zero.
    charges,credits,gaps = (z.IntVector(v,8) for v in ("charge","credit","gap"))
    ready = z.And(dom,keys(pid,dex),words(slot,rent,funds,capital),
        rent>0,funds>0,ordered,words(*charges,*credits,*gaps),
        gross==capital+z.Sum(credits),debt==z.Sum(charges),
        *(z.Implies(size<=i,charges[i]+credits[i]+gaps[i]==0) for i in range(8)))
    args = dict(tag=pick.walk,opcode=pick.walk,exchange=dex,linked=dex,
        dex_rent=funds,dex_marker=1480934480,rent=rent,marker=PFLO,size_bytes=904,
        count=size,**{"a"+str(i):x for i,x in enumerate(flags)})
    entry = native("walk_call_entry",p,args,dict(capital=capital,
                    free=0,debt=0,spare=0,previous=0))
    prove("Exit initialized at the same portfolio",ready,z.And(entry.admit,
          entry.free==capital,entry.debt==0,entry.spare==0,entry.previous==0,size<=8))
    cash = excess(visit.remaining,z.Sum(gaps))
    prove("Exit empty walk is 10 and makes no change",z.And(ready,size==0),
          z.And(pick.walk==10,cash==capital))
    for tag in (10,12):
        for count in range(int(tag==12),9):
            d = instruction(tag,pid,slot,dex=dex,p=p,markets=books[:count])
            constructor("Unsigned walk "+str(tag)+" rows "+str(count),d,
                z.And(ready,size==count),pick.walk==tag,
                z.And(entry.admit,pick.admit,visit.admit,gate.admit,
                      cash==excess(excess(gross,debt),z.Sum(gaps))),
                [(p,104,capital,cash)])
    prove("Exit constructed walk total including unbounded debt",dom,z.And(
        pick.admit,visit.admit,gate.admit,pick.walk==z.If(debt<=gross,10,12),
        visit.remaining==excess(gross,debt),gate.spare==visit.remaining))

    # Arbitrary unvisited holder of a winding or resolved market. The
    # raw arithmetic cut is the same as in the two-pass source proof.
    g,earlier,later,old,rise,fall,lock,initial,pending = z.Ints(
        "gain earlier untouched removed rise fall lock initial tail_rises")
    surplus = z.Int("unassigned")
    owed = surplus+earlier+g+later
    prefix = z.And(keys(p),words(initial,g,rise,fall,lock,owed),
        earlier>=0,later>=0,old>=0,surplus>=0,initial==surplus+old+g+later)
    b = native("walk_call_book",p,dict(rise=rise,fall=fall),
        dict(gain=g,owed=owed,lock=lock,due=0,used=0))
    credit = least(rise,MAX-owed)
    loss = excess(fall,g+credit)
    prove("Exit holder replaces exactly one contribution even on cap",prefix,z.And(
        b.admit,b.owed==surplus+earlier+b.gain+later,b.used+b.due==loss,
        b.lock+b.used==lock,b.gain<=b.owed,initial==surplus+old+g+later))
    uncut = z.And(prefix,pending>=0,owed+rise+pending<=MAX)
    full = native("exit_pending",p,dict(rise=rise,fall=fall),
        dict(gain=g,owed=owed,pending=rise+pending))
    prove("Exit optional NoGainCut advances at the same native write",uncut,z.And(
        full.admit,b.gain==full.gain,b.owed==full.owed,b.gain==excess(g+rise,fall),
        full.pending==pending,b.owed+pending<=MAX))
    # Only the suffix disappears. The excess remains part of owedThen.
    prove("Exit owedThen includes the full suffix and no other holder",
          z.And(uncut,later==0),b.owed==initial+earlier+b.gain-(old+g))


def survivor(native):
    # At a winding market, only a broken position can be removed by
    # the walk. On NoContracts use the same trigger and buffer debit.
    # The actual close count, not an assumed removal bit, controls 13.
    p,status,side,u,raw,missing,stake,gain,pool,cross,lent,buffer,legs,n,tag = z.Ints(
        "holder status side units basis missing stake gain pool cross lent buffer legs count tag")
    live = status==0
    pre = z.And(keys(p),words(status,side,u,raw,missing,stake,gain,pool,cross,lent,buffer,legs,n),
        n<8,z.Or(tag==10,tag==12),z.Or(status==0,status==1),z.Or(side==1,side==2),
        0<u,u<=raw,legs>0,pool+cross+buffer+stake<MAX,
        z.Implies(tag==10,missing==0),z.Implies(missing>0,z.And(stake==0,gain==0)))
    mark,elapsed,age,oi,converted,fee = z.Ints("mark elapsed age oi converted threshold")
    pre = z.And(pre,words(mark,elapsed,age,oi,converted,fee),converted<=oi,
                z.Implies(live,z.And(mark>0,elapsed<=age,oi==0,fee==0)))
    trigger = native("walk_call_trigger",p,dict(missing=missing,unpaid=gain,locked=stake,
        threshold=fee,status=status,mark=mark,side=side,age=age,elapsed=elapsed),
        dict(attempt=0,thin=0))
    c = native("walk_call_close",p,dict(attempt=trigger.attempt,missing=missing,stake=stake,
        mark=mark,elapsed=elapsed,age=age,had=oi,converted=converted,raw=raw,units=u),
        dict(state=status,pool=pool,cross=cross,lent=lent,buffer=buffer,legs=legs,closed=n))
    gone = z.And(tag==12,c.closed>n)
    prove("Exit same walk removes or passes on one directional row",pre,z.And(
        trigger.admit,c.admit,c.pool>=pool,
        z.Implies(gone,z.And(gain==0,stake==0,c.legs==legs-1)),
        z.Implies(z.Not(gone),z.Or(tag==10,c.legs==legs)),
        z.Implies(status==1,z.And(c.state==1,gone==(missing>0)))))
    end = native("exit_path_empty",p,dict(missing=missing),
                 dict(state=status,buffer=buffer,own=oi,other=oi))
    stop = z.And(tag==12,c.state==1)
    new_buffer = z.If(tag==12,c.buffer,buffer)
    prove("Exit NoContracts goes directly to WindsDown or the next holder",
        z.And(pre,live),z.And(end.admit,end.buffer==new_buffer,
            stop==(end.state==1),z.Implies(stop,z.And(gone,new_buffer==0)),
            z.Implies(z.Not(stop),z.Or(tag==10,c.state==0))))


def row(project,native):
    # Pass the result of 10/12 to the same occupied physical index. An
    # absent or flat row never consumes a clear. Also allow already-
    # resolved markets, which only participate in the claim pass.
    p,m,slot,status,side,u,gone,index,gain,stake,capital,locked,legs,oi = z.Ints(
        "portfolio market physical status side units gone entry gain stake cash total legs interest")
    pre = z.And(keys(p,m),p!=m,words(slot,status,side,u,gone,index,gain,stake,
        capital,locked,legs,oi),slot<8,status<=2,side<=2,gone<=1,
        (side==0)==(u==0),stake<=locked,capital+locked<=MAX,
        z.Implies(gone==1,z.And(side!=0,gain==0,stake==0)),
        z.Implies(side==0,stake==0),z.Implies(status==2,side==0),
        z.Implies(status==0,oi==0),z.Implies(z.And(side!=0,gone==0),legs>0))
    # mm and im are carried independently. No synthesized margin is
    # needed for the next action or for crediting a surviving lock.
    mm,im = z.Ints("mm im")
    pre = z.And(pre,words(mm,im),stake<=mm,z.Implies(u==0,z.And(mm==0,im==0)))
    written = native("walk_call_row",p,dict(gone=gone,side=side,units=u),
        dict(entry=index,unpaid=gain,mm=mm,im=im,lock=stake,cleared=0))
    keep = written.cleared==0
    remaining = z.If(keep,u,0)
    debt,gross = z.Ints("debt gross")
    pre = z.And(pre,words(gross,debt),gross<MAX)
    route = native("exit_route",p,dict(gross=gross,debt=debt,occupied=bit(keep),
        side=z.If(keep,side,0),gain=written.unpaid,slot=slot),dict(walk=0,clear=0,claim=0,wire=0))
    clear = route.clear==13
    a = native("exit_clear",p,dict(status=status,interest=oi),
        dict(capital=capital,total=locked,locked=written.lock,
             units=remaining,gain=written.unpaid,legs=legs))
    def select(old,new):
        return z.If(clear,new,old)
    cash,locks = select(capital,a.capital),select(locked,a.total)
    new_stake,new_units = select(written.lock,a.locked),select(remaining,a.units)
    pending = select(written.unpaid,a.gain)
    prove("Exit construct clear and retain claim from the row written by the walk",pre,z.And(
         written.admit,route.admit,clear==(remaining>0),written.unpaid==gain,
         z.Implies(clear,z.And(a.admit,written.entry==index,a.legs==legs-1)),
         cash+locks==capital+locked,new_units==0,new_stake==0,pending==gain,
         (route.claim==17)==(pending>0),route.wire==z.If(pending>0,17+256*slot,0)))
    pid,clock = z.Ints("pid clock")
    constructor("Unsigned clear",instruction(13,pid,clock,p=p,m=m),
        z.And(pre,keys(pid),words(clock)),clear,z.And(written.admit,route.admit,a.admit),
        [(p,104,capital,a.capital),(p,112,locked,a.total),(m,352,legs,a.legs),
         (p,136+96*slot+48,remaining,a.units),(p,136+96*slot+88,written.lock,a.locked)])
    return observe(project,"exit_history_row",5,dict(slot=slot),
        dict(cash=capital,locked=locked,stake=written.lock,units=remaining,gain=written.unpaid),
        dict(cash=cash,locked=locks,stake=new_stake,units=new_units,gain=pending,
             clear=route.clear,wire=route.wire),pre,"Exit ordered walk to clear to claim")


def dated(native):
    # Strengthen the same lifetime induction with the upper date bound
    # needed by Exit. A fresh allocation restarts at active. The only
    # transitions to winding are the dated stores of 12 and 14, as
    # checked in current_lifetime.transition and current_walk.
    m,first,t,now,s,w,n = z.Ints("market first slot now stage since next_stage")
    def valid(stage,since,slot):
        return z.And(first<=slot,stage<=2,
            z.Implies(stage==1,z.And(first<=since,since<=slot)),
            z.Implies(stage==2,first<slot))
    prove("Exit date at creation or reuse",words(first,w),valid(0,w,first))
    step = z.And(keys(m),words(first,t,now,s,w,n),t<=now,valid(s,w,t),
        z.Or(n==s,z.And(s==0,n==1),z.And(s==1,n==2,w<now)))
    a = native("market_clock",m,dict(origin=first,now=now,next_stage=n),
               dict(stage=s,since=w,slot=t))
    prove("Exit windDownSlot never lies after the current clock",step,z.And(
        a.admit,a.slot==now,a.stage==n,a.since==z.If(z.And(s==0,n==1),now,w),
        valid(a.stage,a.since,a.slot)))


def wind_and_resolve(native):
    # One element of AllOver. The exact windDownSlot set by 14, or
    # retained on a pre-existing winding market, is the input to 16.
    # OwnExitEver stops before resolution and can stay in the first slot.
    m,s,now,since,last,age,rent,later = z.Ints("m s now since last age rent later")
    start = z.And(keys(m),words(s,now,since,last,age,rent),s<=2,rent>0,
        z.Implies(s==0,last+age<now),z.Implies(s==1,since<=now))
    w = native("wind_down",m,dict(record_rent=rent,record_marker=MKTP,slot=now),
        dict(status=s,last_slot=last,max_age=age,wind_down_slot=since))
    state = z.If(s==0,w.status,s)
    date = z.If(s==0,w.wind_down_slot,since)
    prove("Exit wind now including the own-only path",start,z.And(
        z.Implies(s==0,w.admit),state==z.If(s==2,2,1),date==z.If(s==0,now,since)))
    initial,pool,owed,num,den = z.Ints("pool_before pool_at_resolution owed numerator denominator")
    pre = z.And(start,words(later,initial,pool,owed,num,den),now<=later,
         z.Or(now<later,s==2,z.And(s==1,since<now)),z.Implies(s!=2,initial<=pool))
    r = native("exit_release",m,dict(slot=later,starting_pool=initial),
        dict(status=state,since=date,pool=pool,gains=owed,numerator=num,denominator=den))
    resolve = state==1
    prove("Exit first and later slots on the same market",pre,z.And(
         resolve==(s!=2),z.Implies(resolve,z.And(r.admit,r.status==2,
         r.denominator==owed,r.numerator==least(pool,owed),
         r.numerator>=least(initial,owed),date<later)),
         z.Implies(z.Not(resolve),z.And(s==2,state==2))))
    pid = z.Int("pid")
    constructor("Unsigned wind",instruction(14,pid,now,m=m),
                z.And(start,keys(pid)),s==0,w.admit,
                [(m,4,s,w.status),(m,456,since,w.wind_down_slot)])
    constructor("Unsigned resolve",instruction(16,pid,later,m=m),
                z.And(pre,keys(pid)),s!=2,r.admit,
                [(m,4,state,r.status),(m,456,date,r.since),(m,360,pool,r.pool),
                 (m,376,owed,r.gains),(m,408,num,r.numerator),(m,416,den,r.denominator)])
    # Resolve neither a second time nor in the slot 14 used. Indexing
    # both loops by the same member enforces identity across the shift.
    a,b,i = z.Ints("first later_calls markets_done")
    inv = lambda x,y,n:z.And(x>=0,y>=0,x<=n,y<=n)
    prove("Exit wind/resolve paired induction",z.And(pre,inv(a,b,i)),
          inv(a+bit(s==0),b+bit(resolve),i+1))


def coverage():
    # The exact Euclidean cut of 17 is the same share at the start
    # and at the claim. Derive the next ratio guarantee, including
    # last-claim redistribution and the zero denominator convention.
    n,d,g,t,p,q = z.Reals("num den gain total pool share")
    base = z.And(0<=n,n<=d,0<=p,n<=p)
    prove("Exit coverage just resolved",base,d*n<=p*d,"QF_NRA")
    pre = z.And(n>=0,d>=n,p>=0,g>=0,g<=t,t*n<=p*d,q>=0,
                z.If(d==0,q==0,q*d<=g*n))
    prove("Exit coverage remains for every unpaid suffix",pre,z.And(
        q<=g,q<=p,(t-g)*n<=z.If(t==g,0,p-q)*d),"QF_NRA")
    # Taking floors at each member does not create a shortfall for
    # a later member. In particular there is no positive last demand
    # on a denominator of zero.
    prove("Exit zero ratio",z.And(pre,d==0),z.And(n==0,q==0),"QF_NRA")


def claims(project,native):
    # The retained gain can come from an already-flat position. Every
    # position of a resolved market is flat. The same input key, slot,
    # amount, nominal balance, and fixed ratio are used by all three
    # native programs. Their guards must follow from the suffix invariant.
    p,m,j,cash,locks,pool,owed,gain,share,n,d = z.Ints(
        "p m slot capital retained_locks pool total row_gain share numerator denominator")
    initial,loss,risk,paid = z.Ints("initial_money lossNow lockAtRisk prior_shares")
    floor = excess(initial,loss+risk)
    money = cash+locks
    prefix = z.And(keys(p,m),p!=m,words(j,cash,locks,pool,owed,gain,share,n,d,initial),
        j<8,gain>0,gain<=owed,n<=d,share<=gain,share<=pool,z.Implies(d==0,share==0),
        money+pool<MAX,loss>=0,risk>=0,paid>=0,floor+paid<=money)
    # 'money' counts the SAME holder's retained locks. They can be
    # positive in NobodyStuckEver. Only the full withdrawals have none.
    a = native("exit_collect",p,dict(share=share),
             dict(capital=cash,gain=gain,owed=owed,pool=pool,numerator=n,denominator=d))
    b = native("exit_path_claim",p,dict(slot=j,share=share),dict(capital=cash,gain=gain,total=owed))
    c = native("exit_paid",p,dict(share=share),dict(capital=money,floor_money=floor,gained=paid))
    prove("Exit claim before a suffix, preserving all remaining locks",prefix,z.And(
        a.admit,b.admit,c.admit,a.capital==b.capital,a.gain==b.gain,b.gain==0,
        b.total==a.owed,a.owed==owed-gain,a.numerator==n,a.denominator==d,
        a.pool==z.If(owed==gain,0,pool-share),
        a.capital+locks==c.capital,c.gained==paid+share,
        c.floor_money+c.gained<=a.capital+locks,
        initial+paid+share<=a.capital+locks+loss+risk))
    # A holder without a position contributes zero and consumes neither
    # a call nor a denominator share. A paid position cannot reappear.
    prove("Exit paid floor base with retained locks",z.And(words(initial,cash,locks),
          loss>=0,risk>=0,initial<=money+loss+risk),floor<=money)
    pid,clock = z.Ints("pid clock")
    constructor("Unsigned claim",instruction(17,pid,clock,p=p,m=m,position=j),
        z.And(prefix,keys(pid),words(clock)),gain>0,z.And(a.admit,b.admit,c.admit),
        [(p,104,cash,a.capital),(p,136+96*j+64,gain,a.gain),(m,360,pool,a.pool),
         (m,376,owed,a.owed),(m,408,n,a.numerator),(m,416,d,a.denominator)])
    return observe(project,"exit_history_claim",4,dict(share=share),
        dict(cash=cash,locked=locks,floor_money=floor,previous=paid),
        dict(cash=a.capital,locked=locks,floor_money=c.floor_money,
             previous=c.gained,money=c.capital),prefix,"Exit PaidOut includes other locked money")


def payment(pid,slot,dex,p,owner,dest,mint,vault,token):
    # An owner need not be a token authority of the recipient. SPL
    # authority is the DEX vault, as in the generated PaysOut check.
    d = instruction(7,pid,slot,dex=dex,p=p,destination=dest,owner=owner,
                    mint=mint,vault=vault,token=token)
    word = sum(z.IntVal(v)*(256**i) for i,v in enumerate(d.data[1:]))
    roles = [k for k,_ in d.metas]
    require(len(d.data)==9 and d.data[0]==7 and
            tuple(mut for _,mut in d.metas)==(False,True,False,True,False,True,False),
            "Exit withdrawal instruction")
    return d,word,z.And(keys(*roles),z.Distinct(*roles))


def leave(project,native):
    pid,slot,dex,p,owner,dest,mint,vault,token,k = z.Ints(
        "pid slot dex p owner destination mint vault token watched")
    d,word,roles = payment(pid,slot,dex,p,owner,dest,mint,vault,token)
    cap,flag,initial,v,prior,rest,here,more,unpaid = z.Ints(
        "cash flag original_vault remaining_vault spent remainder destination_balance due_here pending")
    # Each iteration peels a head off the *original* list. No alias
    # with a later portfolio is permitted. The recipient may repeat.
    # Track one arbitrary k, including when it is not this destination.
    old,credited = z.Ints("old_balance credited")
    watched = old+credited
    ask = cap>0
    hit = k==dest
    amount = z.If(word==ALL,cap,word)
    delta = z.If(hit,cap,0)
    inv = z.And(words(initial,v,cap,old,watched),fits(flag,4),keys(pid,p,k),words(slot),
        prior>=0,v+prior==initial,rest>=0,cap+rest<=v,credited>=0,credited<=prior,
        0<=unpaid,unpaid<=rest,watched+delta+unpaid<=MAX,
        z.Implies(ask,z.And(roles,words(here),0<=more,more<=rest,here+cap+more<=MAX,
                        z.Implies(hit,z.And(here==watched,more==unpaid)))))
    batch = native("leave_batch",p,dict(amount=word,tail_due=rest,same_due=more),
         dict(capital=cap,locked=0,vault=v,received=here,bankrupt=flag),("authority",d.sg[0]))
    step = native("exit_path_leave",p,dict(word=word,sent=amount,still_owed=more),
          dict(capital=cap,vault=v,tokens=here),("owner_key",d.sg[0]))
    prove("Exit Leave.step constructs both native guards",z.And(inv,ask),z.And(
        batch.admit,step.admit,word==ALL,amount==cap,d.sg[0]==owner,
        d.metas[1][0]==p,d.metas[3][0]==dest,d.pid==pid,d.slot==slot,
        batch.received==step.tokens,batch.capital==step.capital,
        batch.vault==step.vault,batch.locked==0,batch.bankrupt==0))
    sent = z.If(ask,amount,0)
    nxt = z.If(ask,batch.vault,v)
    balance = z.If(z.And(ask,hit),step.tokens,watched)
    next_flag = z.If(ask,batch.bankrupt,flag)
    new_cap = z.If(ask,step.capital,cap)
    outcome = z.And(nxt+prior+sent==initial,rest<=nxt,credited+delta<=prior+sent,
        balance==old+credited+delta,balance+unpaid<=MAX,
        new_cap==0,next_flag==z.If(cap==0,flag,0))
    prove("Exit Leave.cons consumes asking and paidTo together",inv,outcome)
    prove("Exit Leave.done records exactly the original claims",
          z.And(inv,rest==0),z.And(nxt+prior+cap==initial,balance==old+credited+delta))
    # No role constraints for a skipped cell. Even a nonreceivable
    # destination key is harmless if there is no corresponding attempt.
    prove("Exit skipped with no CanReceive",z.And(inv,cap==0,dest==vault),
          z.And(nxt==v,balance==watched,next_flag==flag,sent==0))
    constructor("Leave.step",d,inv,ask,z.And(batch.admit,step.admit,amount==cap),
        [(p,104,cap,step.capital),(p,4,flag,batch.bankrupt),
         (vault,64,v,step.vault),(dest,64,here,step.tokens)])
    return observe(project,"exit_history_leave",4,dict(same=bit(hit)),
        dict(cash=cap,flag=flag,vault=v,watched=watched),
        dict(cash=new_cap,flag=next_flag,vault=nxt,watched=balance,calls=bit(ask)),
        inv,"Exit signature and asking over shared recipients")


def always(project,native):
    pid,slot,dex,p,owner,dest,mint,vault,token = z.Ints(
        "pid slot dex p owner dest mint vault token")
    d,word,roles = payment(pid,slot,dex,p,owner,dest,mint,vault,token)
    close = instruction(19,d.pid,d.slot,p=d.metas[1][0],owner=d.sg[0])
    cap,v,received,rent,refund = z.Ints("capital amount_vault received rent refund")
    pre = z.And(roles,keys(pid),words(slot,cap,v,received,rent,refund),rent>0,
                cap<=v,received+cap<=MAX,rent+refund<=MAX)
    # The withdrawal/close proof binds all eight rows of the generated
    # 19 to the *post* of 7. Replay the checked owner-close predicate on
    # that same empty table and debit, also at a zero starting balance.
    a = native("always_can_close",p,dict(amount=word),
        dict(capital=cap,vault=v,received=received,rent=rent,refund=refund),
        ("beneficiary",d.sg[0]))
    args = dict(source_key=close.metas[0][0],rent=rent,record_marker=PFLO,recipient=owner,
                capital=a.capital,locked=0,maintenance=0,initial=0)
    args.update({"active"+str(i):0 for i in range(8)})
    b = native("close_rent",close.metas[1][0],args,dict(refund=refund),("balances",close.sg[0]))
    prove("Exit same-slot 7 then 19 without a balance in the signature",pre,z.And(
        a.admit,b.admit,word==MAX,len(close.data)==1,close.data[0]==19,
        close.metas[0][1],close.metas[1][1],close.sg[0]==d.sg[0],close.slot==d.slot,
        a.vault+cap==v,a.received==received+cap,a.capital==0,
        b.refund==a.refund,b.refund==refund+rent,a.rent==0))
    constructor("owner withdraw",d,pre,z.BoolVal(True),a.admit,
        [(p,104,cap,a.capital),(vault,64,v,a.vault),(dest,64,received,a.received)])
    constructor("owner close",close,pre,z.BoolVal(True),z.And(a.admit,b.admit),
        [(p,104,a.capital,Z),(p,-1,rent,a.rent),(owner,-1,refund,b.refund)])
    return observations(project,"exit_history_close",6,
        {"word":word,"balances.key":p,"signer_key.key":d.sg[0],
         "balances.cash":cap,"balances.tokens":received,"balances.vault":v,
         "balances.rent":rent,"balances.owner_sol":refund},
        {"balances.cash":a.capital,"balances.tokens":a.received,"balances.vault":a.vault,
         "balances.rent":a.rent,"balances.owner_sol":b.refund},
        "signer_key",pre,"Exit fixed two-instruction owner transaction")


def verify(project,history):
    native = Native(project,history)
    indexed_history()
    dated(native)
    wind_and_resolve(native)
    walk(native)
    survivor(native)
    release = row(project,native)
    coverage()
    claim = claims(project,native)
    prefixes()
    withdraw = leave(project,native)
    close = always(project,native)
    return dict(scope=__doc__,targets=[*TARGETS,"Exit.AlwaysCanClose"],
        contracts=[release,claim,withdraw,close],source_sha256=native.hashes,
        uses=native.used,history_proved=False,formal_equivalence=False)
