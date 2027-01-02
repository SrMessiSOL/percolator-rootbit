"""Structural part of TradingWorks, ReducingAtTheMarkWorks, Works and
AnsweredTradesWork. Consume the same bounded_paths trace as the economic
checks. In particular the second search sees the actual pre-store array,
not an extra copy of the wallet reconstructed from the entry records.
"""
from collections import defaultdict
import z3 as z

from rb.bounded_paths import read_bytes
from backing_invariants import MAX, prove, require, words
from current_offer_state import Edges, roles, same

Z = z.IntVal
EMPTY = Z(8)


def bit(p):
    return z.If(p,1,0)


def hit_step(pos,busy,match,j):
    return z.If(busy,z.If(match,z.If(pos==EMPTY,Z(j),pos),pos),pos)


def spare_step(pos,busy,j):
    return z.If(busy,pos,z.If(pos==EMPTY,Z(j),pos))


def route(tag):
    # Assign every occupied position the rank of its market in Passed.
    # Strict Pairwise and a single chain make both id and key injective
    # on ranks. Sane identifies the stored number with the market id.
    i,n,r,a,b,k,l = z.Ints("visit length rank number other key another")
    order = z.And(0<=i,i<n,n<=16,0<=r,r<n,0<a,0<b,
                  z.Implies(i<r,a<b),z.Implies(r<i,b<a),
                  z.Implies(i==r,z.And(a==b,k==l)),z.Implies(k==l,a==b))
    prove("Passed equal id selects the named key",order,
          z.And((a==b)==(i==r),(k==l)==(i==r)))
    # Sum by slot then by market. The first-hit mask below loses no
    # summands because positions on one portfolio have distinct markets.
    one = z.Sum([bit(z.And(j<n,r==j)) for j in range(16)])
    prove("Passed every live row contributes exactly once",
          z.And(0<=n,n<=16,-1<=r,r<n),one==bit(r>=0))
    live = z.IntVector("occupied",8)
    match = z.IntVector("hit",8)
    lookup = z.And(*(z.And(0<=x,x<=y,y<=1) for x,y in zip(match,live)),z.Sum(match)<=1)
    found,spare,count = EMPTY,EMPTY,Z(0)
    for j,(x,y) in enumerate(zip(match,live)):
        busy = y!=0
        count = z.If(busy,z.If(x==1,z.If(found==EMPTY,count+1,count),count),count)
        found = hit_step(found,busy,x==1,j)
        spare = spare_step(spare,busy,j)
    place = z.If(found==EMPTY,spare,found)
    prove("Passed first-hit increment and occupied index",lookup,z.And(
        count==z.Sum(match),(found==8)==(count==0),
        *(z.Implies(x==1,found==j) for j,x in enumerate(match))))
    # For a miss, EightPlaces reserves an additional place. For 15
    # there is only one order. CanBeTaken gives a hit on the loser
    # and TakerIsReady gives room on the taker.
    used = z.Sum(live)
    needs = bit(z.Sum(match)==0)
    room = z.Or(z.Sum(match)==1,used<8) if tag==15 else used+needs<=8
    prove("Fill obtains either the exact hit or the first empty slot",
          z.And(lookup,room),z.And(0<=place,place<8,
          *(z.Implies(place==j,z.Or(x==1,z.And(y==0,
                *(live[h]==1 for h in range(j))))) for j,(x,y) in enumerate(zip(match,live)))))
    # For an arbitrary row, a write replaces an empty or current rank.
    # The market id and key occupy separate words. Even an inactive
    # result cannot change the lookup of a later rank.
    old,new,cur,later = z.Ints("incoming outgoing current later")
    selected = z.Bool("selected")
    prove("Earlier fills leave all later matches in the original slot",
        z.And(0<=cur,cur<later,later<16,-1<=old,old<16,
              z.Implies(selected,z.Or(old==-1,old==cur)),
              new==z.If(selected,z.If(z.Bool("retained"),cur,-1),old)),
        z.And((new==later)==(old==later),z.Implies(old==later,z.Not(selected))))
    done,left,busy,total = z.Ints("new_slots remaining physical union_size")
    # done counts distinct absent markets already reserved, including
    # those that would disappear at finish. left includes this visit.
    prove("EightPlaces induction through every filtered prefix",
        z.And(lookup,0<=done,needs<=left,busy==used,busy<=a+done,
              0<=a,total==a+done+left,total<=8),
        z.And(used+needs<=8,busy+needs<=a+(done+needs),
              total==a+(done+needs)+(left-needs)))
    prove("Each selected address is a complete position",z.And(0<=i,i<8),
          z.And(i*96<=672,i*96%96==0,136+i*96+96<=904))
    # Filter the same sixteen wire entries for request and application.
    # For 15 the single request follows from asked.length = 1.
    flags = z.IntVector("included",16)
    total = z.Sum(flags)
    domain = z.And(*(z.And(0<=f,f<=1) for f in flags),
                   total==1 if tag==15 else total<=8)
    prior,flag = z.Ints("prior flag")
    prove("Rank carry and skip",z.And(0<=prior,prior<16,0<=flag,flag<=1),
          z.If(flag==1,prior+1,prior)==prior+flag)
    before,consumed = Z(0),Z(0)
    cuts = []
    for flag in flags:
        cuts.append(z.Implies(flag==1,z.And(before<8,consumed<total,consumed==before)))
        before = before+flag
        consumed = consumed+flag
    prove("Order ordinal equals quote ordinal",domain,
          z.And(*cuts,before==total,consumed==total))
    # Append at the current weight. To read a lower digit j, split x
    # into prefix above j, the digit, and the lower remainder. The
    # appended place adds a multiple of 16 to the upper quotient.
    x,d,h,v,r = z.Ints("prefix digit upper earlier remainder")
    for rank in range(8):
        w = 16**rank
        extended = x+w*d
        prove(f"Finish reads new digit at rank {rank}",
              z.And(0<=x,x<w,1<=d,d<=8),
              z.And(extended<16*w,extended/w==d,d%16==d,extended/(16*w)==0))
        if not rank:
            continue
        # j=rank-1. h may already include arbitrarily many later places.
        base = 16**(rank-1)
        encoded = base*(16*h+v)+r
        prove(f"Finish reads original digit at rank {rank-1}",
              z.And(h>=0,0<=v,v<=8,0<=r,r<base),
              z.And(encoded/base==16*h+v,(16*h+v)%16==v,
                    (16*h+v)/16==h))



class Walk(Edges):
    def __init__(self,tag,t,source):
        super().__init__(tag,t)
        self.lines = defaultdict(list)
        self.bound = set()
        for line,s in enumerate(source.splitlines(),1):
            if s.strip().startswith("require "):
                self.lines[s.strip()[8:].rsplit(" else ",1)[0]].append(line)

    def check(self,name,value,loops=(),gate=z.BoolVal(True),which=0):
        line = self.lines[name][which]
        ev = self.guards[line,loops]
        same(ev.path,gate,("visit path",self.tag,name,line,loops))
        same(ev.value,value,("visit value",self.tag,name,line,loops))
        self.bound.add((line,loops))

    def entry(self):
        t = self.trace
        v = t.initial
        if self.tag==15:
            return  # TheseAccounts and wire checked by takeover admission
        self.check(f"tag == {self.tag}",v["tag"]==Z(self.tag))
        self.check("dex.marker == 1480934480",v["dex.marker"]==Z(1480934480))
        for p in roles(self.tag):
            self.check(f"data_len({p}) == 904",v[p+".size"]==Z(904))
            self.check(f"{p}.marker == 1330398800",v[p+".marker"]==Z(1330398800))
            self.check(f"{p}.exchange == dex.key",v[p+".exchange"]==v["dex.key"])
        self.check("bid.holder == buyer.key",v["bid.holder"]==v["buyer.key"])
        self.check("wire_len() >= 1 + len(trade_books) * 18",t.wire_len>=Z(1)+t.length*18)
        if self.tag==11:
            self.check("ask.holder == seller.key",v["ask.holder"]==v["seller.key"])
            return
        self.check("ask.holder != buyer.key",v["ask.holder"]!=v["buyer.key"])
        self.check("context.owner == matcher_program.key",v["context.owner"]==v["matcher_program.key"])
        self.check("context.lamports != 0",v["context.lamports"]!=Z(0))
        self.check("ask.matcher == context.key",v["ask.matcher"]==v["context.key"])
        key = read_bytes(t.entry_memory["ask"],Z(72)-136,32)
        self.check("is_zero(ask, 72, 32) == 0",bit(key==0)==Z(0))
        # The matcher test uses the memory view of the very same key.
        require(t.layout["ask"]["matcher"]==(72,"pubkey"),"matcher offset")
        same(z.simplify(key),z.simplify(z.Sum([
            v["ask.matcher"]/(1<<(8*i))%256%256*(1<<(8*i)) for i in range(32)])),
            "decoded matcher bytes")
        word = z.Int("matcherKey")
        # A zero weighted sum forces every nonnegative digit to zero.
        # Peeling a zero digit then leaves a smaller positive quotient.
        digits = z.IntVector("key_byte",32)
        prove("Matcher zero bytes",z.And(*(d>=0 for d in digits),
              z.Sum([d*(1<<(8*i)) for i,d in enumerate(digits)])==0),
              z.And(*(d==0 for d in digits)))
        prove("A nonzero key cannot have all zero digits",
              z.And(0<word,word%256==0),word/256>0)
        prove("Matcher radix exhaustion",z.And(0<word,word<1<<256),
              z.And(word/(1<<256)==0,*(
                  (word/(1<<(8*i)))/256==word/(1<<(8*i+8)) for i in range(32))))
        call, = t.calls
        count = t.env["offered"]
        same(call["fixed"][0],Z(2)+count*256,"request header")
        same(call["count"],count*6,"six words per offer")
        nonce = v["context.nonce"]
        successor = z.If(nonce!=Z(MAX),nonce+1,Z(0))
        same(call["fixed"][1],successor,"request sequence")
        self.check("context.lamports != 0",t.env["context.lamports"]!=Z(0),which=1)
        self.check("context.header == 1413829197",t.env["context.header"]==Z(1413829197))
        self.check("context.nonce == nonce",t.env["context.nonce"]==successor)
        reply = t.memory["context"]
        for field,off in (("header",0),("nonce",8)):
            same(t.env["context."+field],read_bytes(reply,Z(off-144),8),"actual matcher reply")
        self.check("consumed == offered",t.env["consumed"]==count)
        q = z.Int("offerCount")
        prove("MatcherAnswers sequence and complete prefix",z.And(words(word),0<=q,q<=8),
              z.And(z.If(word!=MAX,word+1,0)==(word+1)%(MAX+1),6*q<=48,16+16*q<=144))

    def markets(self):
        t = self.trace
        v = t.initial
        prev = self.one("var","last_id").value
        same(prev,Z(0),"market id base")
        for i in range(16):
            row = (i,)
            gate = i<t.length
            key = f"market[{i}]."
            number = v[key+"number"]
            self.check("market.marker == 1347701581",v[key+"marker"]==Z(1347701581),row,gate)
            self.check("market.exchange == dex.key",v[key+"exchange"]==v["dex.key"],row,gate)
            self.check("market.number > last_id",number>prev,row,gate)
            assign = self.one("set","last_id",row)
            same(assign.path,gate,"enabled market")
            same(assign.value,number,"current market")
            same(assign.before,prev,"previous market")
            prev = z.If(gate,number,prev)
            active = z.And(gate,self.one("let","arg0",row).value!=Z(0))
            self.check("offered < 8",self.one("set","offered",row).before<EMPTY,row,active)
            if self.tag==23:
                consumed = self.one("set","consumed",row).before
                self.check("consumed < offered",consumed<t.env["offered"],row,active)
        same(t.env["last_id"],prev,"ordered id carry")

    def portfolio(self,h,role):
        t = self.trace
        entry = t.entry_memory[role]
        used = self.one("var","used"+h).value
        covered = self.one("var","covered"+h).value
        same(used,Z(0),"empty live count")
        same(covered,Z(0),"empty hit count")
        for j in range(8):
            base = Z(136)+Z(j)*96
            busy = read_bytes(entry,base-136,1)!=Z(0)
            step = self.one("set","used"+h,(j,))
            same(step.path,busy,"live byte")
            same(step.before,used,"live count")
            same(step.value,used+1,"next live count")
            used = z.If(busy,used+1,used)
            digit = self.one("let","finish"+h+"index1",(j,)).value
            self.check("finish"+h+"index1 <= 8",digit<=EMPTY,(j,),digit!=Z(0))
        same(t.env["used"+h],used,"exact initial size")
        for i in range(16):
            row = (i,)
            number = t.initial[f"market[{i}].number"]
            key = t.initial[f"market[{i}].key"]
            enabled = i<t.length
            active = z.And(enabled,self.one("let","arg0",row).value!=Z(0))
            writes = self.writes[role][12*i:12*i+12]
            same(writes[0].value,number,"reserve this id")
            for limb in range(4):
                same(writes[limb+1].value,key/(1<<(64*limb))%(1<<64),"reserve this key")
            for visit,(gate,memory) in enumerate(((enabled,entry),(active,writes[0].before))):
                name = ("place" if visit else "idx")+h
                pos = self.one("var",name,row).value
                same(pos,EMPTY,"search sentinel")
                if visit:
                    spare = self.one("var","free"+h,row).value
                    same(spare,EMPTY,"empty slot sentinel")
                hits = covered
                for j in range(8):
                    loops = (i,j)
                    at = self.get("let","at_row",loops)[visit]
                    base = Z(136)+Z(j)*96
                    same(at.value,base,"slot start")
                    same(at.path,gate,"enabled search")
                    busy = read_bytes(memory,base-136,1)!=Z(0)
                    match = read_bytes(memory,base+8-136,8)==number
                    first = z.And(z.And(z.And(gate,busy),match),pos==EMPTY)
                    stored = read_bytes(memory,base+16-136,32)
                    self.check(f"key_matches({role}, at_row + 16, market) == 1",
                               bit(stored==key)==Z(1),loops,first,visit)
                    found = self.one("set",name,loops)
                    same(found.path,first,"first id hit")
                    same(found.before,pos,"prior hit")
                    same(found.value,Z(j),"matching physical slot")
                    if visit:
                        free = self.one("set","free"+h,loops)
                        same(free.before,spare,"prior empty slot")
                        same(free.value,Z(j),"free physical slot")
                        same(free.path,z.And(z.And(gate,z.Not(busy)),spare==EMPTY),"first free")
                        spare = spare_step(spare,busy,j)
                    else:
                        inc = self.one("set","covered"+h,loops)
                        same(inc.before,hits,"prefix hits")
                        same(inc.path,first,"exactly one coverage increment")
                        same(inc.value,hits+1,"coverage successor")
                        hits = z.If(busy,z.If(match,z.If(pos==EMPTY,hits+1,hits),hits),hits)
                    pos = hit_step(pos,busy,match,j)
                if not visit:
                    covered = z.If(enabled,hits,covered)
                    same(self.one("let","row"+h,row).value,Z(136)+pos*96,"read selected input")
                    continue
                fallback = self.one("set",name,row)
                same(fallback.before,pos,"complete id search")
                same(fallback.path,z.And(gate,pos==EMPTY),"fallback on miss only")
                same(fallback.value,spare,"complete spare search")
                place = z.If(pos==EMPTY,spare,pos)
                for occurrence in range(2):
                    self.check(name+" < 8",place<EMPTY,row,gate,occurrence)
                offset = place*96
                same(self.one("let","offset"+h,row).value,offset,"reservation address")
                same(self.one("let","step_tail_"+h,row).value,offset,"economic address")
                self.check("step_tail_"+h+" <= 672",offset<=Z(672),row,gate)
                self.check("step_tail_"+h+" % 96 == 0",offset%96==Z(0),row,gate)
        same(t.env["covered"+h],covered,"exact final coverage")
        self.check("covered"+h+" == used"+h,covered==used)


def verify(tag,t,source):
    e = Walk(tag,t,source)
    failures = []
    for f,args in ((route,(tag,)),(e.entry,()),(e.markets,()),
                   (e.portfolio,("0",roles(tag)[0])),(e.portfolio,("1",roles(tag)[1]))):
        try:
            f(*args)
        except Exception as error:
            failures.append(error)
    if failures:
        raise ExceptionGroup("offer traversal",failures)
    print("Passed traversal",tag,len(e.bound),"guard instances",flush=True)
    return dict(guard_sites=sorted({line for line,_ in e.bound}),instances=len(e.bound),
                order="first-hit, first-free on miss, finish in filtered order",
                market_capacity=16,slots=8)
