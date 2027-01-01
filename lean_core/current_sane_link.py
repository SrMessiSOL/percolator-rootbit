"""EntryStep.ours: from successful scans and physical writes to Sane.

Recover a permutation of occupied slots from the guards of 10/12, not
from the Works premise. Prove distinct reservations for 11/15/23 through
the delayed finish. Carry the original active byte on surviving walk
records, check the erased bytes, derive the margin and lock bounds on
the same records, and join the physical header reductions to sumOf.

The local source cuts still require input Sane, stable account identities
and roles, the fixed loader, successful checked store semantics and the
stated rounded arithmetic. The claims are about these record projections,
not arbitrary bytes accepted by an executable.
"""
from hashlib import sha256
import json
import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import TAGS
from current_counts import PINS as WALK
from current_equity import sums
from current_headers import header
from current_market_limits import NOTIONAL, OI
from current_no_rug import relation
from current_reached import CAP, bit, certify
from current_records import Opening
from current_walk import writes
from source_offer import PINS, shape
from source_walk import parse, terminal

Z = z.IntVal(0)


def at(v,k):
    return z.Sum(*(z.If(k==i,x,0) for i,x in enumerate(v)))


def scan(project,refs):
    # Per prefix, the slot identity until a wipe or insertion can only
    # be the old one. A touched slot has a number <= the last cursor,
    # or was cleared by 10/12. No canonical active byte is assumed.
    active,ids,keys = (z.IntVector(n,8) for n in ("active","id","key"))
    taken = z.BoolVector("taken",8)
    prev,mid,target = z.Ints("previous sought market_key")
    typed = z.And(words(prev,mid,*ids),mid>prev,0<=target,target<2**256,
            *(z.And(0<=v,v<256,0<=k,k<2**256,(v==0)==(m==0))
              for v,k,m in zip(active,keys,ids,strict=True)))
    unique = z.And(*(z.Implies(active[i]!=0,ids[i]!=ids[j])
                     for i in range(8) for j in range(i)))
    first,free = z.IntVal(8),z.IntVal(8)
    for j in range(8):
        first = z.If(z.And(first==8,active[j]!=0,ids[j]==mid),j,first)
        free = z.If(z.And(free==8,active[j]==0),j,free)
    # Current slots before a visit, including any earlier modifications.
    # In either walk pass, a successful lookup MUST find an occupied slot.
    # The first, read-only pass of an offer counts only actual hits.
    a,b,visit = relation(project,"walk_call_visit",refs)
    d = z.And(typed,visit,a["balances.previous"]==prev,a["mid"]==mid,
              a["selected"]==first,a["position_key"]==at(keys,first),a["market_key"]==target)
    prove("Sane accepted walk cursor names an occupied row",d,z.And(
          first<8,first>=0,at(active,first)!=0,at(ids,first)==mid,
          at(keys,first)==target,b["offset"]==96*first,b["previous"]==mid))
    before = z.And(*(z.Implies(taken[j],ids[j]<=prev) for j in range(8)))
    new_hit = z.And(*(z.Implies(first==j,z.Not(taken[j])) for j in range(8)))
    prove("Sane any actual hit is fresh on the ordered pass",
          z.And(typed,before,first<8),new_hit)

    # Establish coverage by counting *distinct* successful selections.
    # The entry counter is made of comparisons to zero, not a byte sum.
    x,y,enter = relation(project,"walk_call_entry",refs)
    original = z.IntVector("original_active",8)
    binding = z.And(enter,*(z.And(0<=v,v<256,x["a"+str(i)]==bit(v!=0))
                  for i,v in enumerate(original)))
    empty = [z.BoolVal(False)]*8
    def covered(flags,n):
        return z.And(n==z.Sum(*(bit(v) for v in flags)),
                     *(z.Implies(v,original[j]!=0) for j,v in enumerate(flags)))
    prove("Sane zero visits and initial cursor",binding,z.And(
          x["count"]<=8,y["previous"]==0,covered(empty,0)))
    n,pos = z.Ints("visited_count position_index")
    distinct = z.And(0<=pos,pos<8,
         *(z.Implies(pos==j,z.And(z.Not(taken[j]),original[j]!=0)) for j in range(8)))
    # An unvisited slot still contains its initial byte. Show that
    # the selected slot is one of those original occupied positions.
    unchanged = z.And(*(z.Implies(z.Not(taken[j]),active[j]==original[j]) for j in range(8)))
    prove("Sane walk prefix selects an original slot",z.And(d,before,unchanged,new_hit,pos==first),
          distinct)
    added = [z.Or(v,pos==j) for j,v in enumerate(taken)]
    prove("Sane increment is a new slot",z.And(covered(taken,n),distinct),
          covered(added,n+1))
    prove("Sane successful pass is a permutation",
          z.And(binding,covered(taken,x["count"])),
          z.And(*(taken[j]==(original[j]!=0) for j in range(8))))

    # Filled rows remain occupied until finish even on zero raw result.
    # The guards and first-free fallback, rather than any assumed
    # inequality of two selected indices, imply distinct placements.
    place = z.If(first==8,free,first)
    busy = z.And(*(z.Implies(taken[j],active[j]!=0) for j in range(8)))
    ok = z.And(typed,unique,before,busy,place<8,
               z.Implies(first<8,at(keys,first)==target))
    fresh = z.And(*(z.Implies(place==j,z.Not(taken[j])) for j in range(8)))
    prove("Sane ordered fill cannot reuse a reserved slot",ok,z.And(
          fresh,z.Or(z.And(at(active,place)==0,at(ids,place)==0),
                     z.And(at(active,place)!=0,at(ids,place)==mid,at(keys,place)==target)),
          *(z.Implies(place!=j,ids[j]!=mid) for j in range(8))))
    prove("Sane ordered fill reserves a previously empty slot",z.And(ok,first==8),
          z.And(fresh,at(active,place)==0))
    prove("Sane ordered fill retains a noncanonical occupied slot",
          z.And(ok,first<8,at(active,place)>1),z.And(fresh,place==first))

    # One selected byte and number at a time. In 10/12 the active
    # byte is never rewritten on retention. An offer reserves one even
    # when the new basis and gain are both zero.
    j,s,flag,number = z.Ints("watched_slot new_side old_flag old_id")
    seen,clear,offer = z.Bools("seen wipe offer")
    old = z.And(words(prev,mid,number),mid>prev,0<=j,j<8,0<=pos,pos<8,
          0<=flag,flag<256,0<=s,s<=2,z.Implies(seen,number<=prev),
          z.Implies(z.And(seen,offer),flag!=0),z.Implies(pos==j,z.Not(seen)),
          z.Implies(z.And(pos==j,z.Not(offer)),z.And(flag!=0,number==mid)))
    erased = z.And(z.Not(offer),clear)
    new_number = z.If(pos==j,z.If(erased,0,mid),number)
    new_flag = z.If(pos==j,z.If(offer,(1+256*s)%256,z.If(clear,0,flag)),flag)
    seen1 = z.Or(seen,pos==j)
    prove("Sane cursor invariant under insertion, retention or erasure",old,z.And(
          z.Implies(seen1,new_number<=mid),
          z.Implies(z.And(seen1,offer),new_flag!=0),
          z.Implies(z.Not(seen1),z.And(new_flag==flag,new_number==number)),
          z.Implies(z.And(pos==j,offer),new_flag==1)))
    # Every operation at a selected index leaves all twelve words at
    # another index intact. A wipe visits every lane of its target.
    lane,other,value = z.Ints("word sibling_word old_value")
    off = 136+96*pos+8*lane
    watch = 136+96*j+8*other
    bound = z.And(old,0<=lane,lane<12,0<=other,other<12,words(value))
    prove("Sane physical rows partition exactly 768 bytes",bound,z.And(
          off>=136,off+8<=904,(off==watch)==z.And(pos==j,lane==other),
          z.Implies(off!=watch,z.Or(off+8<=watch,watch+8<=off))))
    cell = value
    for k in range(12):
        cell = z.If(136+96*pos+8*k==watch,0,cell)
    prove("Sane wipe writes every word and no sibling",bound,
          cell==z.If(j==pos,0,value))


def opening(project,source):
    p = Opening(source)
    d = z.And(*p.domain,p.ok)
    a = p.after
    prove("Sane opening initializes every physical word",d,z.And(
          *(a["portfolio",136+8*i,8]==0 for i in range(96)),
          *(a["portfolio",i,8]==0 for i in (112,120,128))))
    return header(project,"Sane opening all vacant",d,
                  [a["portfolio",136+96*j+88,8] for j in range(8)],a["portfolio",112,8])


def walk(project,refs,tag,source):
    _,tail = parse(source,tag,count_closes=tag==12)
    lines = [""]+[s.strip().replace("look_","") for s in source.splitlines()]
    second = 685 if tag==10 else 681
    require(lines[47:627]==lines[second:second+580],"walk settlement handoff")
    if tag==12:
        writes(lines)
    # These are the narrowing sites checked by current_walk_call.
    # The rounded value/share bounds come from the ceiling lemmas in
    # current_market_limits. A market may have OI=0 and positive raw.
    contracts,raw,oi,minimum = z.Ints("contracts raw oi minimum")
    i,j,row = relation(project,"walk_call_row",refs)
    u,s = i["units"],i["side"]
    origin,mid,other,status = z.Ints("occupied current_id sibling status")
    margin_args = [words(contracts,raw,oi,minimum),contracts<=oi,oi<=OI,oi<=raw,
                   u<=raw,minimum>0,minimum<=NOTIONAL]
    m = []
    for name in ("mm","im"):
        a,b,r = relation(project,"walk_call_margin",refs)
        margin_args.extend([r,a["units"]==u,a["minimum"]==minimum,
              a["share"]<=NOTIONAL,a["cushion"]==z.If(raw<=oi,0,(contracts+1999999)/2000000)])
        m.append(b["margin"])
    mm,im = m
    caps = z.And(mm<=CAP,im<=CAP,z.Implies(u==0,z.And(mm==0,im==0)))
    prove("Sane "+str(tag)+" shared converted margin caps",z.And(*margin_args),caps)
    # Replay uses the smaller of the remaining lock and the new mm.
    # A lock top-up on a flat position is therefore impossible.
    x,y,step = relation(project,"walk_call_step",refs)
    left = z.Int("left_after_booking")
    step_in = z.And(*margin_args,step,words(left),x["kept"]==least(left,mm),x["margin"]==mm)
    step_out = z.And(caps,y["lock"]<=mm,z.Implies(u==0,y["lock"]==0))
    prove("Sane "+str(tag)+" paid lock follows margin",step_in,step_out)
    end_status = status
    closed = Z
    choose = z.BoolVal(True)
    if tag==12:
        c,t,close = relation(project,"walk_call_close",refs)
        choose = z.And(close,c["attempt"]<=1,c["balances.state"]==status,
                 c["units"]==u,c["had"]==oi,c["raw"]==raw,c["stake"]==y["lock"],
                 c["missing"]==y["missing"],
                 *(c["balances."+k]==y[k] for k in ("pool","cross","lent")))
        closed = t["closed"]-c["balances.closed"]
        end_status = t["state"]
        prove("Sane 12 actual erase flag and status",choose,
              z.And(0<=closed,closed<=1,z.Or(end_status==status,z.And(status==0,end_status==1))))
    # No output margins, canonical occupied byte or assumed flat lock
    # in this domain. The five retained words come from the same visit.
    ok = z.And(step_in,choose,row,i["balances.lock"]==y["lock"],i["gone"]==closed,
           i["balances.mm"]==mm,i["balances.im"]==im,0<origin,origin<256,
           words(mid,other),mid>0,mid!=other,0<=status,status<256,
           s<=2,(s==0)==(u==0),z.Implies(s!=0,status!=2))
    kept = j["cleared"]==0
    byte = z.If(kept,origin,0)
    typed = z.And(j["mm"]<=CAP,j["im"]<=CAP,j["lock"]<=j["mm"],
            z.Implies(z.Not(kept),z.And(*(j[k]==0 for k in ("mm","im","lock","entry","unpaid")))),
            z.Implies(z.And(kept,s==0),z.And(j["unpaid"]>0,j["mm"]==0,j["im"]==0)),
            z.Implies(z.And(kept,s!=0),end_status!=2),(byte!=0)==kept)
    prove("Sane "+str(tag)+" final record",ok,typed)
    prove("Sane "+str(tag)+" retain original active byte",z.And(ok,origin>1,kept),byte==origin)
    # Supply the proven cut to the native post-row observation. Use
    # an unrestricted nonzero original byte and normalize presence only.
    out = certify(project,"Sane linked walk "+str(tag),z.And(ok,typed),mid,end_status,other,
          bit(byte!=0),z.If(kept,mid,0),z.If(kept,s,0),z.If(kept,u,0),
          j["unpaid"],j["mm"],j["im"],j["lock"])

    stores = {}
    bounds,accepted,_,_ = terminal(tail,count_closes=tag==12,outputs=stores)
    # On success every initially occupied row has been visited once.
    # Each final column is now bounded by 2^57, including lock, so
    # even the actual checked reductions have room for all eight rows.
    columns = {name:z.IntVector("column_"+str(at),8) for name,at in
               (("mm",208),("im",216),("locked",224))}
    dom = z.And(bounds,*(v<=CAP for vs in columns.values() for v in vs))
    prove("Sane "+str(tag)+" successful physical reduction",dom,accepted)
    return [out]+[header(project,"Sane walk "+str(tag)+" sumOf "+name,dom,cells,stores[name])
                  for name,cells in columns.items()]


def offered(project,refs,tag,source):
    shape(tag,source)
    # The placement proof uses first-hit fallback. The active byte
    # supplied here is the byte of that actual slot, not a Boolean.
    h,k,slot = relation(project,"sane_slot",refs)
    a,b,packed = relation(project,"count_trade_leg",refs)
    m,n,cache = relation(project,"cached_margins",refs)
    _,market,admit = relation(project,"offer_call_atmark" if tag==15 else "offer_call_price",refs)
    prior = h["balances.used"]
    side,basis = b["side"],b["basis"]
    # Finish branches. Trade performs a checked top-up against the
    # computed mm. Takeover writes the lock in the step itself.
    if tag==15:
        gain,lock = z.Ints("remaining_gain retained_lock")
        from current_flat import Slice
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        first = lines.index("var calc537:u64 = 0")
        last = lines.index("store64(tail(taker), step_tail_0 + 0, step_fn4_calc5)")
        stage = Slice(lines[first:last])
        for i,name in enumerate(("taker","loser")):
            def value(off):
                prefix = f"store64(tail({name}), step_tail_{i} + {off}, "
                stmt, = [s for s in lines if s.startswith(prefix)]
                return stage.env[stmt[len(prefix):-1]]
            flag,locked = value(0),value(88)
            prove("Sane takeover flat lock "+name,stage.domain(flag,locked),
                  z.Implies(flag==1,locked==0))
        finish = z.And(words(gain,lock),z.Implies(side==0,lock==0))
    else:
        x,y,step = relation(project,"trade_top_up",refs)
        finish = z.And(step,x["margin"]==n["mm"])
        gain,lock = y["unpaid"],y["locked"]
    wipe = z.And(lock==0,basis==0,gain==0)
    dom = z.And(slot,prior<256,packed,cache,m["units"]==basis,admit,
                finish,h["erased"]==bit(wipe))
    prove("Sane "+str(tag)+" reservation to finish",dom,z.And(
          z.Implies(side==0,z.And(n["mm"]==0,n["im"]==0,lock==0)),
          (k["used"]!=0)==z.Or(basis>0,gain>0),z.Implies(wipe,z.And(side==0,k["number"]==0))))
    return certify(project,"Sane linked finished row "+str(tag),dom,h["market_id"],
                   market["status"],h["other_id"],k["used"],k["number"],
                   side,basis,gain,n["mm"],n["im"],lock)


def headers(project,src):
    # A one-row contribution disappearing in 13 or 17 must be removed
    # from exactly the corresponding header. Claim starts with a flat
    # row, so the unchanged header in 17 has the same meaning.
    from source_search import Indexed,contract
    from source_claim import Claim,linear,promises
    specs = []
    p = Indexed(src[13])
    fields = [(112,88),(120,72),(128,80)]
    d = z.And(contract(p)["domain"],p.ok)
    for offset,rel in fields:
        cells = z.IntVector("old_"+str(offset),8)
        old,post = p.before["portfolio",offset,8],p.after["portfolio",offset,8]
        before = z.And(d,words(*cells),old==z.Sum(cells),p.original[rel]==at(cells,p.i))
        replacements = [z.If(p.i==j,p.row[rel],v) for j,v in enumerate(cells)]
        prove("Sane 13 subtract only the selected row "+str(rel),before,z.And(
              p.row[rel]==0,post==z.Sum(replacements)))
        specs.append(header(project,"Sane 13 physical sum "+str(rel),
                            before,replacements,post))
    q = Claim(src[17])
    _,_,prod,ratio = promises(q)
    value,amount = z.Ints("claim_product claim_ratio")
    def read(v):
        return linear(z.simplify(z.substitute(v,(ratio,amount),(prod,value))))
    accepted = z.And(*q.domain,read(q.ok),0<=value,value<=MAX**2,0<=amount,amount<=MAX**2)
    prove("Sane 17 only a flat row and a complete wipe",accepted,z.And(
          q.leg[1,1]==0,*(read(v)==0 for _,v in q.clear)))
    require(set(dict(q.clear))==set(range(0,96,8)) and
            all(role!="portfolio" or not 112<=off<136 for _,(role,off,_) in q.stores),
            "claim physical write set")
    idx,total = z.Ints("claim_place sum_of")
    cells = z.IntVector("claim_header_column",8)
    old = z.And(words(*cells,total),0<=idx,idx<8,total==z.Sum(cells),at(cells,idx)==0)
    replaced = [z.If(idx==j,0,v) for j,v in enumerate(cells)]
    specs.append(header(project,"Sane 17 unchanged flat header",old,replaced,total))
    return specs


def verify(project,history):
    def read(name):
        return json.loads((project/(name+".json")).read_bytes())
    linked = read("current-sane_history")
    expected = {str(t):history["selectors"][str(t)]["source_sha256"] for t in TAGS}
    require(linked["source_sha256"]==expected,"stale Sane history")
    offers = read("offer-control")
    require(any("round-trip" in s for s in offers["z3_proved"]),"missing finish replay")
    writers = [t for t in TAGS if any(hi>112 for _,lo,hi in
                                     history["selectors"][str(t)]["portfolio_write_ranges"])]
    require(writers==[5,10,11,12,13,15,17,23],"unexpected header or row writer")
    refs,src,bindings = {},{},{}
    rows = read("inventory")["selectors"]
    for tag in writers:
        k = str(tag)
        raw = (project/rows[k]["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(rows[k]["generated"] and rows[k]["source_sha256"]==expected[k]==digest,
                "unbound position writer "+k)
        if tag in PINS:
            require(offers["selectors"][k]["source_sha256"]==PINS[tag][1]==digest,
                    "changed placement "+k)
        else:
            require(WALK[tag]==digest,"changed portfolio writer "+k)
        src[tag],bindings[k] = raw.decode("ascii"),digest
    scan(project,refs)
    contracts = [opening(project,src[5])]
    for tag in (10,12):
        contracts.extend(walk(project,refs,tag,src[tag]))
    for tag in (11,15,23):
        contracts.append(offered(project,refs,tag,src[tag]))
        lines = [s.strip() for s in src[tag].splitlines()]
        for i,role in enumerate(("taker","loser") if tag==15 else ("bid","ask")):
            value,ok = sums(lines,i,role)
            cells = z.IntVector(role+"_locks",8)
            flags = z.IntVector(role+"_active",8)
            incoming = z.And(ok,*(z.Implies(a==0,v==0) for a,v in zip(flags,cells,strict=True)))
            selected = [z.If(a!=0,v,0) for a,v in zip(flags,cells,strict=True)]
            contracts.append(header(project,"Sane "+str(tag)+" sumOf "+role,incoming,selected,value))
    contracts.extend(headers(project,src))
    uses = {}
    for name in ("walk_call","count_trade","market_limits","offer_call","slots","equity"):
        report = read("current-"+name)
        specs = report.get("contracts",[])
        if name=="equity":
            specs = [spec for case in report["selectors"].values() for spec in case["contracts"]]
        for spec in specs:
            file = spec["file"]
            if file in refs:
                require(refs[file]==spec["sha256"] and spec["verification"]["status"]=="proved",
                        "unproved local relation "+file)
                uses[file] = name
    require(set(uses)==set(refs),"unbound source relations "+str(set(refs)-set(uses)))
    return dict(scope=__doc__,targets=["Headline.KeepsSane","Headline.StaysSane"],
                contracts=contracts,relations=refs,uses=uses,source_sha256=bindings,
                assumptions=["Incoming Sane on the monitored DEX and all DEXes for 13.",
                    "The pinned layout, checked reads and writes and stable distinct records.",
                    "Rounded share and conversion cuts, posted role orientation, matcher frame."],
                history_proved=False,formal_equivalence=False)
