"""Passed and EightPlaces on the same ordered scan, fill and finish.

The market list is strictly ordered by id. For either portfolio the number
of different keys in positions ++ traded is the number of occupied slots
plus the positive orders missing a row. A reserved slot counts until
finish, even if a reduction empties it. Selector 15 uses the one requested
market and TakerIsReady instead of assuming EightPlaces. Assumes the
decoded ABI, Sane, stable instruction data, sequential nonaliasing reads
and writes, and the checked callback and matcher frames.
"""
from hashlib import sha256
import json
import z3 as z

from backing_invariants import prove, require, words
from current_trading import observe
from current_no_rug import relation
from source_offer import PINS, shape


def bit(b):
    return z.If(b,1,0)


def row():
    # For one market the untouched input row either exists exactly
    # once or is absent. Under Passed each initial row has a key in
    # the sorted list. In particular an equal id forces that same key.
    here,there,at,other,k,l = z.Ints("id1 id2 index1 index2 key1 key2")
    ordered = z.And(0<=at,at<16,0<=other,other<16,
        z.Implies(at<other,here<there),z.Implies(other<at,there<here),
        z.Implies(at==other,z.And(here==there,k==l)),
        z.Implies(k==l,here==there))
    prove("Passed nonaliasing lookup both passes",ordered,z.And(
          (here==there)==(at==other),(k==l)==(at==other)))
    # Strengthen coverage to an equivalence. No incoming row may
    # contribute twice or share a market id with a sibling.
    present = z.IntVector("present",8)
    visits = z.IntVector("visits",8)
    cover = z.And(*(z.And(0<=v,v<=p,p<=1) for v,p in zip(visits,present)))
    prove("Passed exact coverage by first hits",cover,
          (z.Sum(visits)==z.Sum(present))==z.And(*(v==p for v,p in zip(visits,present))))
    # Reify the search in shape / scan. The first available slot is
    # needed exactly for a miss. The hit test runs before free fallback.
    busy = z.IntVector("busy",8)
    matches = z.IntVector("match",8)
    hit,spare = z.IntVal(8),z.IntVal(8)
    for i in range(8):
        hit = z.If(z.And(hit==8,matches[i]==1),i,hit)
        spare = z.If(z.And(spare==8,busy[i]==0),i,spare)
    place = z.If(hit==8,spare,hit)
    used = z.Sum(busy)
    domain = z.And(*(z.And(0<=m,m<=p,p<=1) for m,p in zip(matches,busy)),z.Sum(matches)<=1)
    prove("EightPlaces search availability",domain,z.And(
        (hit==8)==(z.Sum(matches)==0),(spare==8)==(used==8),
        (place<8)==(used+bit(hit==8)<=8)))
    # For an arbitrary later wire id, changing *this* reserved place
    # cannot create or eliminate a match. This is why both passes can
    # use the incoming hit mask, including on rows with zero result.
    pre,post,j,cur,nxt = z.Ints("before after at current next")
    same = j==place
    dom = z.And(domain,place<8,0<=j,j<8,cur>0,nxt>cur,
          pre>=0,z.Implies(same,pre==z.If(hit<8,cur,0)),
          post==z.If(same,cur,pre))
    prove("EightPlaces all later matches frame",dom,z.And(
          (pre==nxt)==(post==nxt),z.Implies(same,post!=0)))
    for i in range(8):
        prove("EightPlaces selected slot "+str(i),z.And(domain,place==i),
              z.And(busy[i]==bit(hit<8),matches[i]==bit(hit<8)))


def ordered(project,refs):
    m,n,gate = relation(project,"offer_call_market",refs)
    a,b,reply = relation(project,"answered_row",refs)
    # Same rank at preflight, quote consumption and physical fill.
    # In particular padding wires of quantity zero cannot advance it.
    q = m["quantity"]
    rank = m["balances.offered"]
    pair = z.And(gate,reply,a["requested"]==q,a["balances.cursor"]==rank,
                 n["offered"]<=a["offered"])
    prove("23 reply advancement equals positive prefix length",pair,
          z.And(b["cursor"]==n["offered"],(b["quantity"]==0)==(q==0),
          z.Implies(q>0,z.And(b["quote_at"]==16+16*rank,
                        b["request_at"]==16+48*rank,rank<a["offered"]))))
    # Check totality of the *rank* guard before consuming a good
    # answer. The other CPI fields are covered in current_answered.
    wires = z.IntVector("wire_qty",16)
    length = z.Int("market_length")
    active = [bit(z.And(i<length,q!=0)) for i,q in enumerate(wires)]
    total = z.Sum(active)
    for i in range(16):
        rank = z.Sum(active[:i]) if i else z.IntVal(0)
        prove("Offer positive order "+str(i),z.And(words(*wires),length<=16,
              i<length,total<=8),z.And(rank<=total,z.Implies(wires[i]>0,rank<total),
              1+18*i+18<=1+18*length,1+8*i+8<=1+8*length))


def pair(project,refs,tag):
    ta,tb,take = relation(project,"offer_call_select",refs)
    ma,mb,make = relation(project,"offer_call_select",refs)
    inputs,before,after = {},{},{}
    rank,count = z.Ints("rank count")
    premises = [words(rank,count),rank<count,count<=8]
    if tag==15:
        premises.append(count==1)
    for s,a,b,sel in (("t",ta,tb,take),("m",ma,mb,make)):
        used,pending,tail = z.Ints("used_"+s+" pending_"+s+" tail_"+s)
        hit,spare = a["first"],a["spare"]
        miss = bit(hit==8)
        frame = z.And(words(used,pending,tail,hit,spare),hit<=8,spare<=8,
                  (spare==8)==(used==8),z.Implies(hit<8,used>0),
                  pending==miss+tail,tail<=count-rank-1)
        # For 15 the losing position is directional. Only the taker
        # needs an extra slot, guaranteed by TakerIsReady.
        room = (z.And(used<8,miss==1) if s=="t" else z.And(used<=8,miss==0)) if tag==15 else used+pending<=8
        premises.extend((frame,room))
        prove(str(tag)+" EightPlaces admission "+s,z.And(*premises),
              z.And(used+pending<=8,z.Or(hit<8,spare<8),used+miss+tail==used+pending))
        premises.append(sel)
        inputs.update({"hit_"+s:hit,"spare_"+s:spare})
        before.update({"used_"+s:used,"pending_"+s:pending})
        after.update({"used_"+s:used+miss,"pending_"+s:tail,"place_"+s:b["position"]})
    before.update(rank=rank,count=count)
    after.update(rank=rank+1,count=count)
    return observe(project,"offer_route",7,inputs,before,after,z.And(*premises),
                   "Offer "+str(tag)+" both reserved positions")


def verify(project,history):
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    refs,hashes = {},{}
    row()
    ordered(project,refs)
    reports = []
    for tag in (11,15,23):
        key = str(tag)
        raw = (project/rows[key]["output"]).read_bytes()
        hashes[key] = sha256(raw).hexdigest()
        require(hashes[key]==PINS[tag][1]==rows[key]["source_sha256"]==
                history["selectors"][key]["source_sha256"],"Offer binding "+key)
        shape(tag,raw.decode("ascii"))
        reports.append(pair(project,refs,tag))
    used = set()
    for name in ("offer_call","answered"):
        source = json.loads((project/("current-"+name+".json")).read_bytes())
        for spec in source["contracts"]:
            if spec["file"] in refs:
                require(spec["sha256"]==refs[spec["file"]] and
                        spec["verification"]["status"]=="proved","changed "+name)
                used.add(spec["file"])
    require(used==set(refs),"unchecked offer relation")
    return dict(targets=["TradeOp11.TradingWorks","TradeOp11.ReducingAtTheMarkWorks",
                         "TradeOp23.AnsweredTradesWork","TakeoverText.Works"],
                scope=__doc__,source_sha256=hashes,relations=refs,contracts=reports,
                whole_call_admission=False,formal_equivalence=False)
