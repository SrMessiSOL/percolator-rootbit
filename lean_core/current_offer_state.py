"""State composition for the three sufficient OfferCall directions.

Trace checks bind both visits to the same wire, register carries to the
next enabled row, each port's twelve word writes and finish stores to the
same symbolic memories, and the final rescan to both published headers.
An induction over disjoint positions connects the economic prefixes to
those rescan sums. For a takeover the old headers are replaced once,
even if the remaining portion of the loser is cleared.

Use the decoded Sane/VaultCovers ledger, distinct roles and ordered
markets, the setup and traversal of the corresponding Lean sentence,
the scalar conclusions and arithmetic cuts of current_trade_path and
current_takeover_path and, for 23, MatcherAnswers for the actual reply.
These are sufficient directions, not characterizations of every success.
The source-level argument uses manual composition at the economic cuts.
Trace links do not themselves prove that every implicit checked operation
succeeds, executable CPI semantics, compilation or a reachable history.
"""
from collections import defaultdict
from hashlib import sha256
import json
import re

import z3 as z
from rb.bounded_paths import read_bytes, write_bytes

from backing_invariants import MAX, least, prove, require, words
from current_affords import fragment
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_trading import observe
from source_offer import PINS, shape
import current_trade_path as trade
import current_takeover_path as takeover


CAP = 2**57
LABELS = {
    11: ("TradeOp11.TradingWorks", "TradeOp11.ReducingAtTheMarkWorks"),
    15: ("TakeoverText.Works",),
    23: ("TradeOp23.AnsweredTradesWork",),
}
FIELDS = ("cash","locked","mm","im")
ZERO = z.IntVal(0)


def roles(tag):
    return ("taker","loser") if tag==15 else ("bid","ask")


def same(a,b,label):
    # Never pretty-print (or simplify) the full, shared execution DAG.
    require(z.eq(a,b),label)


class Edges:
    """Check actual merges with the arithmetic subterms kept opaque.

    At a boundary the only permitted values are the prior value and
    the RHSs of the writes being joined. Abstract the leaves of the
    expression and its Boolean selectors by identity, not by name.
    This also works for array-valued expressions after tail writes.
    """

    def __init__(self,tag,trace):
        self.tag = tag
        self.trace = trace
        self.byname = defaultdict(list)
        self.writes = defaultdict(list)
        self.calls = []
        self.guards = {}
        self.cut_count = 0
        self.checked = set()
        self.rescan = {}
        for event in trace.events:
            if event.op=="require":
                self.guards[event.line,tuple(event.loops)] = event
            elif event.op=="invoke":
                self.calls.append(event)
            elif event.op=="store64":
                self.writes[event.name].append(event)
            elif event.op in ("var","let","set"):
                self.byname[event.op,event.name,tuple(event.loops)].append(event)

    def get(self,op,name,loops=()):
        return self.byname[op,name,loops]

    def one(self,op,name,loops=()):
        events = self.get(op,name,loops)
        require(len(events)==1,("Offer trace unique event",self.tag,op,name,loops,len(events)))
        return events[0]

    def merged(self,old,changes,result,label,enabled=None):
        # Each change is (path, RHS), in program order. In particular
        # the lock store precedes the conditional clearing of a trade.
        self.cut_count += 1
        if not changes:
            same(old,result,label)
            return
        atoms,values = {},{}

        def path(t):
            if z.is_true(t) or z.is_false(t):
                return t
            if z.is_and(t):
                return z.And(*(path(a) for a in t.children()))
            if z.is_or(t):
                return z.Or(*(path(a) for a in t.children()))
            if z.is_not(t):
                return z.Not(path(t.arg(0)))
            key = t.get_id()
            if key not in atoms:
                atoms[key] = z.Bool("offer_condition_"+str(len(atoms)))
            return atoms[key]

        def leaf(t):
            return z.IntVal(values.setdefault(t.get_id(),len(values)))

        def decode(t,depth=0):
            if t.get_id() in values:
                return leaf(t)
            require(depth<8 and z.is_app_of(t,z.Z3_OP_ITE),("unidentified offer value",label))
            return z.If(path(t.arg(0)),decode(t.arg(1),depth+1),decode(t.arg(2),depth+1))

        expected = leaf(old)
        for cond,new in changes:
            expected = z.If(path(cond),leaf(new),expected)
        actual = decode(result)
        # There are only a few merge shapes. Cache *after* identifying
        # every leaf with the concrete event from this particular visit.
        law = actual==expected
        if enabled is not None:
            law = z.Implies(path(enabled),law)
        law = z.simplify(law)
        if not z.is_true(law):
            key = law.sexpr()
            if key not in self.checked:
                prove("Offer merge "+str(self.tag)+" "+label,z.BoolVal(True),law)
                self.checked.add(key)

    def carries(self):
        # Compare pre-values as well as assignment results. In the first
        # loop only three registers are changed. Other slots stay put.
        take = self.tag==15
        keys = (("capT","lockT","mmT","imT","capL","lockL","mmL","imL",
                 "gains","other","slot","flags") if take else
                ("dT","fT","gT","pT","counts","dM","fM","gM","pM","slot","credT","credM"))
        scan = ("gains","other","flags") if take else ("counts","credT","credM")
        for j,key in enumerate(keys):
            name = "st_"+key
            before = self.one("var",name).value
            for pass_no in ((0,1) if key in scan else (1,)):
                for i in range(16):
                    pos = (i,)
                    writes = self.get("set",name,pos)
                    require(len(writes)==1+int(key in scan),"Offer write count "+name)
                    step = writes[0 if pass_no==0 else -1]
                    same(before,step.before,"incoming "+name)
                    if pass_no==0:
                        value = self.one("let","arg"+str(scan.index(key)+2),pos)
                        same(value.value,before,"scan sees current "+name)
                        outputs = (149,166,178) if take else (102 if self.tag==23 else 54,194,195)
                        self.local(pos,outputs[scan.index(key)],step.value,step.path,"fn2_calc")
                    else:
                        value = self.one("let","step_carry_"+key,pos)
                        same(value.value,step.value,"fill supplies "+name)
                        same(value.path,step.path,"fill branch "+name)
                    if i<15:
                        next_reads = self.get("set",name,(i+1,))
                        after = next_reads[0 if pass_no==0 else -1].before
                    elif pass_no==0:
                        after = self.get("set",name,(0,))[-1].before
                    else:
                        after = self.trace.env[name]
                    self.merged(before,[(step.path,step.value)],after,name)
                    before = after
            dest = "finishstate"+str(j)
            if not take and j in (1,6):
                # The fT and fM totals flow through the actual settlement
                # subtractions before becoming finish cash.
                value = self.one("let","finishcalc"+("4" if j==1 else "8")).value
            else:
                value = before
            same(self.one("var",dest).value,value,"finish input "+dest)
        for i in range(16):
            row = (i,)
            wire = {11:("buyerOnly","sellerOnly","qty","price"),
                    15:("value",),23:("onlyReduce","buys","qty","limit")}
            for name in wire[self.tag]:
                a,b = self.get("let","leg_"+name,row)
                same(a.value,b.value,"wire differs across visits")
                if name in ("qty","value"):
                    same(a.value,self.one("let","arg0",row).value,"scan wire")
            same(self.one("let","arg1",row).value,self.one("var","st_slot").value,
                 "scan clock")

    def records(self):
        take = self.tag==15
        require(len(self.calls)==int(self.tag==23),"matcher count")
        for i in range(16):
            row = (i,)
            gate = self.one("let","step_tail_0",row).path
            if self.tag==23:
                quote = self.one("let","quote_at",row).value
                for name in ("quote_price","quote_size"):
                    event = self.one("let",name,row)
                    same(event.path,gate,"reply and economic branch")
                    require(self.calls[0].line<event.line,"pre-CPI quote")
                    off = quote if name=="quote_price" else quote+8
                    same(event.value,read_bytes(self.calls[0].value,off-self.trace.prefix["context"],8),
                         "actual quote from owner reply")
            # Both scans load the market's funds and valuation fields
            # before any write to THIS distinct member of the group.
            for n,m in ((2,0),(3,1),(4,2),(5,3),(6,4),(7,5),(9,6),(10,7),
                        (11,8),(12,9),(13,13),(14,14),(15,15),(16,16),(17,17)):
                scan = self.one("let",f"read_{n}",row)
                fill = self.one("let",f"step_read_{m}",row)
                same(scan.value,fill.value,"market changed between passes "+str(n))
                same(fill.path,gate,"market read gate")
            fields = ("realizedPool","insurance","totalPosPnl","insFronted","activeLegs",
                      "oiLong","oiShort","rawBasisLong","rawBasisShort","rewardAccrued")
            codes = ((364,361,362,365,553,392,412,394,414,464) if take else
                     (205,202,203,206,414,233,253,235,255,312))
            for field,code in zip(fields,codes,strict=True):
                event = self.one("set",f"market[{i}]."+field,row)
                same(event.path,gate,"market effect gate")
                n = code+(29 if self.tag==23 else 0)
                self.local(row,n,event.value,gate)
            if not take:
                # Each generated addition takes its *own* previous
                # value, not some fresh operand with the same range.
                names = ("dT","fT","gT","pT","dM","fM","gM","pM","credT","credM","counts")
                codes = ((549,550,551,552,565,566,567,568,595,603,610) if self.tag==23 else
                         (123,458,296,309,175,498,295,310,535,543,550))
                for name,code in zip(names,codes,strict=True):
                    step = self.get("set","st_"+name,row)[-1]
                    rhs = step.value
                    require(z.is_add(rhs),"expected sum "+name)
                    same(rhs.arg(0),step.before,"actual prefix "+name)
                    self.local(row,code,rhs.arg(1),gate)
            else:
                for key,num in (("capL",715),("capT",721)):
                    self.local(row,num,self.one("let","step_carry_"+key,row).value,gate)

    def local(self,row,num,actual,enabled,prefix="step_fn2_calc"):
        name = prefix+str(num)
        decl = self.get("let",name,row)
        if decl:
            same(decl[0].value,actual,"value "+name)
        else:
            old = self.one("var",name,row).value
            assignments = self.get("set",name,row)
            require(assignments,"unassigned "+name)
            self.merged(old,[(e.path,e.value) for e in assignments],actual,name,enabled)

    def ordered(self):
        # Tie selected places to the digit popped at the corresponding
        # finish visit. A filtered-out row updates none of these words.
        streams = ["weight","touched0","touched1"]
        if self.tag==23:
            streams.append("consumed")
        prev = {k:self.one("var",k).value for k in streams}
        for k,v in prev.items():
            same(v,z.IntVal(int(k=="weight")),"empty traversal "+k)
        for i in range(16):
            row = (i,)
            request = self.one("let","arg0",row).value
            gate = z.And(i<self.trace.length,request!=ZERO)
            same(gate,self.one("let","step_tail_0",row).path,"positive order gate")
            weight = prev["weight"]
            if self.tag==23:
                quote = self.one("let","quote_at",row)
                same(quote.value,z.IntVal(16)+prev["consumed"]*16,"current answer index")
            for k in streams:
                e = self.one("set",k,row)
                same(e.path,gate,"conditional update "+k)
                same(e.before,prev[k],"visit input "+k)
                if k=="consumed":
                    rhs = prev[k]+1
                elif k=="weight":
                    rhs = weight*16
                else:
                    coord = self.one("let","step_tail_"+k[-1],row).value
                    place = coord.arg(0)
                    same(coord,place*96,"position stride")
                    rhs = prev[k]+weight*(place+1)
                same(e.value,rhs,"visit expression "+k)
                after = self.one("set",k,(i+1,)).before if i<15 else self.trace.env[k]
                self.merged(prev[k],[(e.path,e.value)],after,k)
                prev[k] = after
        for i,role in enumerate(roles(self.tag)):
            prefix = f"finish{i}"
            bits = self.one("var",prefix+"bits").value
            same(bits,prev["touched"+str(i)],"finish sees exact touched digits")
            for j in range(8):
                digit = self.one("let",prefix+"index1",(j,))
                same(digit.value,bits%16,"next touched digit")
                pos = self.one("let",prefix+"pos",(j,))
                same(pos.path,digit.value!=ZERO,"active touched digit")
                same(pos.value,(digit.value-1)*96,"touched address")
                pop = self.one("set",prefix+"bits",(j,))
                same(pop.value,bits/16,"digit pop")
                bits = pop.value
                if self.tag!=15:
                    update = self.writes[role][16*12+13*j]
                    same(update.path,pos.path,"same top up branch")
                    same(update.offset,pos.value+88,"touched lock")
                    self.local((j,),18+16*i,update.value,pos.path,"finishcalc")
                    cash = self.one("set","finishstate"+str(1+5*i),(j,))
                    same(cash.path,pos.path,"paired cash branch")
                    self.local((j,),16+16*i,cash.value,pos.path,"finishcalc")
            same(bits,self.trace.env[prefix+"bits"],"all touch visits")

    def tails(self):
        for role in roles(self.tag):
            events = self.writes[role]
            same(events[0].before,self.trace.entry_memory[role],"original portfolio "+role)
            require(self.trace.prefix[role]==136,"portfolio layout")
            # The interpreter mirrors header writes at offsets -32..-1.
            # Peel only those four final u64 writes to recover the rescan
            # memory, then reassemble them from the published expressions.
            mem = self.trace.memory[role]
            for _ in range(32):
                require(z.is_store(mem),"missing header byte")
                mem = mem.arg(0)
            self.rescan[role] = mem
            for n,field in enumerate(FIELDS):
                mem = write_bytes(mem,z.IntVal(-32+8*n),self.trace.env[role+"."+field],8)
            same(mem,self.trace.memory[role],"header memory "+role)
            # Each accepted fill writes 5 words
            # of identity before the row, then 7 words of economic data.
            expected = 16*12 + 8*(12+int(self.tag!=15))
            require(len(events)==expected,"unexpected tail schedule "+role)
            for i in range(16):
                chunk = events[12*i:12*i+12]
                for event in chunk:
                    require(tuple(event.loops)==(i,),"fill or visit order")
                    same(event.path,self.one("let","step_tail_0",(i,)).path,"same fill")
                codes = {
                    11: ((213,443,453,457),(214,483,493,497)),
                    23: ((545,546,547,548),(561,562,563,564)),
                    15: ((651,652,653,723),(667,668,669,717)),
                }
                index = roles(self.tag).index(role)
                selected = self.one("let",f"step_tail_{index}",(i,)).value
                scan = self.one("let",f"row{index}",(i,)).value
                step = self.one("let",f"step_row_{index}",(i,)).value
                same(step,z.IntVal(136)+selected,"same slot for step loads and stores")
                # The five market identifier stores precede all seven
                # position loads, which precede the seven economic stores.
                for j,offset in enumerate((0,48,56,64,72,80,88)):
                    a = self.one("set",f"read_{20+7*index+j}",(i,))
                    b = self.one("let",f"step_read_{(28 if self.tag==15 else 25)+7*index+j}",(i,))
                    same(a.value,read_bytes(self.trace.entry_memory[role],scan+offset-136,8),
                         "original scan position")
                    same(b.value,read_bytes(chunk[4].after,step+offset-136,8),
                         "current position after preceding fills")
                for event,offset in zip(chunk,(8,16,24,32,40,0,48,56,64,72,80,88),strict=True):
                    require(z.eq(event.offset,selected+offset) or
                            (offset==0 and z.eq(event.offset,selected)),"different selected slot")
                refs = codes[self.tag][index]
                for event,num in zip(chunk[-4:],refs,strict=True):
                    self.local((i,),num,event.value,event.path)
                for a,b in zip(chunk,chunk[1:]):
                    same(a.after,b.before,"intra-fill memory")
                self.merged(chunk[0].before,[(chunk[-1].path,chunk[-1].after)],
                            events[12*i+12].before,role+" fill memory")
            start = 16*12
            step = 12+int(self.tag!=15)
            for i in range(8):
                block = events[start+i*step:start+(i+1)*step]
                clear = block[-12:]
                n = roles(self.tag).index(role)
                pos = self.one("let",f"finish{n}pos",(i,)).value
                first = 1+9*n if self.tag==15 else 9+16*n
                for j,offset in enumerate((224,208,184,200)):
                    actual = self.one("let","finishcalc"+str(first+j),(i,)).value
                    same(actual,read_bytes(block[0].before,z.IntVal(offset)+pos-136,8),
                         "finish reads current memory")
                for j,event in enumerate(clear):
                    require(tuple(event.loops)==(i,j),"clear order")
                    same(clear[0].path,event.path,"conditional clear")
                    same(event.offset,pos+z.IntVal(j)*8,"clear selected position")
                    same(event.value,ZERO,"clear zero")
                for a,b in zip(block,block[1:]):
                    same(a.after,b.before,"finish memory")
                ops = [(block[0].path,block[0].after)] if step==13 else []
                ops.append((clear[-1].path,clear[-1].after))
                next_memory = events[start+(i+1)*step].before if i<7 else self.rescan[role]
                self.merged(block[0].before,ops,next_memory,role+" finish memory")

    def publish(self):
        take = self.tag==15
        for i,role in enumerate(roles(self.tag)):
            key = "finishstate"+str(4*i if take else 1+5*i)
            side = ("TL" if take else "TM")[i]
            same(self.one("let","input_cap"+side).value,self.trace.initial[role+".cash"],
                 "same old cash "+side)
            if not take:
                # Rebind all four checked cash moves to the just-finished
                # carries from this trace and the original input capital.
                running = self.one("let","input_cap"+side).value
                for j,k in enumerate("dfgp"):
                    amount = self.trace.env["st_"+k+side]
                    value = self.one("let","finishcalc"+str(1+4*i+j)).value
                    same(value,running-amount if j in (0,3) else running+amount,"cash move "+k)
                    running = value
            cash = self.one("var",key).value
            if not take:
                for j in range(8):
                    step = self.one("set",key,(j,))
                    same(cash,step.before,"cash between ordered top ups")
                    same(step.value,self.one("let",f"finishcalc{24+16*i}",(j,)).value,
                         "cash after ordered top up")
                    after = self.one("set",key,(j+1,)).before if j<7 else self.trace.env[key]
                    self.merged(cash,[(step.path,step.value)],after,key)
                    cash = after
            actual = [cash]
            for k in range(3):
                name = f"finish{i}sum{k}"
                running = self.one("var",name).value
                same(running,ZERO,"sum base")
                for j in range(8):
                    event = self.one("set",name,(j,))
                    part = self.one("let",f"finish{i}part{k}",(j,))
                    off = z.IntVal((224,208,216)[k])+z.IntVal(j)*96-136
                    same(part.value,read_bytes(self.rescan[role],off,8),"rescan actual post-state")
                    same(event.before,running,"rescan input")
                    same(event.value,running+part.value,"rescan part")
                    running = event.value
                actual.append(running)
            if not take:
                same(self.one("let","finishcalc"+str(50+23*i)).value,
                     actual[0]+actual[1],"guard reads published cash")
                # Bind each final explicit gate to the actual decision
                # expression in the same unrolled call, before publication.
                for num in ((51,54,61) if i==0 else (74,77,84)):
                    event = self.one("let","finishcalc"+str(num))
                    guard = self.guards[event.line+1,()]
                    require(z.eq(guard.value,event.value>ZERO) or z.eq(guard.value,ZERO<event.value),
                            "final gate "+str(num))
            for field,value in zip(FIELDS,actual,strict=True):
                key = role+"."+field
                same(value,self.one("set",key).value,"header "+key)
                same(value,self.trace.env[key],"published "+key)

    def check(self):
        self.carries()
        self.records()
        self.ordered()
        self.tails()
        self.publish()
        return dict(targets=list(LABELS[self.tag]),joins=self.cut_count,
                    wire_rows=16,header_fields=8,tail_writes=sum(map(len,self.writes.values())),
                    formal_equivalence=False)


def check_trace(tag,trace):
    return Edges(tag,trace).check()


def memory():
    # The exact byte operations used by the trace on an arbitrary
    # integer-indexed symbolic account. Prefix addresses may be negative.
    mem = z.Array("offer_memory",z.IntSort(),z.IntSort())
    at,other,j,value = z.Ints("address other_address byte_index store_word")
    post = write_bytes(mem,at,value,8)
    separate = z.Or(at+8<=other,other+8<=at)
    prove("Offer write preserves every other byte",
          z.And(words(value),0<=j,j<8,separate),
          z.Select(post,other+j)==z.Select(mem,other+j),"QF_AUFLIA")
    # Bind all eight selects to the actual little-endian write, including
    # byte 0. The same result applies to the negative header offsets.
    digits = [z.Select(post,at+i) for i in range(8)]
    powers = [1<<(8*i) for i in range(9)]
    prove("Offer selected bytes after a store",words(value),z.And(*(
        digits[i]==(value/powers[i])%256 for i in range(8))),"QF_AUFLIA")
    same(read_bytes(post,at,8),z.Sum([d%256*powers[i] for i,d in enumerate(digits)]),
         "little endian load")

    # Split the large divisors at their unique Euclidean quotient. An
    # immediate nested div/mod proof on a whole account needlessly mixes
    # selection, aliasing, and the integer digits of unrelated slots.
    q,r,b = z.Ints("quotient residual digit")
    for i in range(8):
        weight = powers[i]
        numerator = q*weight+r
        domain = z.And(q>=0,0<=r,r<weight)
        prove("Offer radix quotient "+str(i),domain,numerator/weight==q)
        # If q is the quotient by this power and q=256*h+b, then
        # 256*h*weight <= value < 256*(h+1)*weight.
        h = z.Int("next_quotient")
        prove("Offer next byte cut "+str(i),
              z.And(domain,q==256*h+b,h>=0,b>=0,b<256),z.And(
              numerator==h*powers[i+1]+b*weight+r,b*weight+r<powers[i+1]))
    prove("Offer selected digit modulo twice",z.And(q>=0,b>=0,b<256),
          ((q*256+b)%256)%256==b)
    quotients = z.IntVector("offer_quotient",9)
    parts = z.IntVector("offer_byte",8)
    decomposition = z.And(words(value),quotients[0]==value,
        *(z.And(quotients[i]==256*quotients[i+1]+parts[i],parts[i]>=0,parts[i]<256)
          for i in range(8)))
    prove("Offer byte reconstruction",decomposition,z.And(quotients[8]==0,
          z.Sum([d*powers[i] for i,d in enumerate(parts)])==value))

    # All read and written scalar columns have distinct addresses unless
    # BOTH the row and column coincide. This also separates the 5 key
    # writes from the 7 economic reads before the replacement.
    row,col,row2,col2 = z.Ints("row column row2 column2")
    addr = row*96+col*8
    other_addr = row2*96+col2*8
    layout = z.And(0<=row,row<8,0<=col,col<12,0<=row2,row2<8,0<=col2,col2<12)
    prove("Offer table bounds and word disjointness",layout,z.And(
        0<=addr,addr+8<=904-136,
        z.Implies(z.Or(row!=row2,col!=col2),
                  z.Or(addr+8<=other_addr,other_addr+8<=addr))))


def row_induction():
    # Arbitrary, distinct table coordinates. Each of the three rescan
    # columns has the same eight physical slots. No assumption about
    # where in the table a market is found or a free place is chosen.
    index,other,insert = z.Ints("selected next_selected inserted")
    cells = z.IntVector("old_cell",8)
    before = z.Sum(cells)
    read = lambda xs,j: z.Sum([z.If(j==i,x,0) for i,x in enumerate(xs)])
    after = [z.If(index==i,insert,x) for i,x in enumerate(cells)]
    # Sane bounds cached margins. An old lock in a traded market
    # need only fit a word. Its replacement is clipped to the new mm.
    bounds = z.And(0<=index,index<8,0<=other,other<8,index!=other,
                   words(*cells,insert))
    prove("Offer exact slot replacement and other lookup",bounds,z.And(
        read(after,index)==insert,read(after,other)==read(cells,other),
        z.Sum(after)+read(cells,index)==before+insert))
    # Keep all prior fills occupied, including a zero-data row awaiting
    # finish. A new market may consume one of the free slots, a hit never
    # consumes a free slot. EightPlaces counts the union, not the sum.
    used,fresh,remaining,adds = z.Ints("occupied added pending allocated")
    need = z.And(used>=0,fresh>=0,remaining>=0,used+fresh+remaining<=8,
                 z.Or(adds==0,adds==1),adds<=remaining)
    prove("Offer reserve all later first visits",need,z.And(
          z.Implies(adds==1,used+fresh<8),used+fresh+adds<=8,
          used+fresh+adds+(remaining-adds)<=8))
    # Low digit is the first nonempty request. The encoded tail may
    # contain any later choices, including one that points at slot 7.
    head,tail,digit = z.Ints("head tail digit")
    for n in range(8):
        weight = 16**n
        put = head+weight*digit
        prove("Offer store touch digit "+str(n),z.And(0<=head,head<weight,1<=digit,digit<=8),
              z.And(put<16*weight,put<=MAX,16*weight<=MAX))
    value = digit+16*tail
    prove("Offer pop first touch",z.And(1<=digit,digit<=8,0<=tail,tail<16**7),
          z.And(value%16==digit,value/16==tail,(digit-1)*96<=672))
    # The rescan sees other rows plus the new ones, whichever visit is
    # last. Empty rows may be erased only if all three columns are zero.
    others,unseen,removed,written,total,new = z.Ints(
        "other_rows not_yet_replaced old_value replaced header new_value")
    # No machine instruction sums the mixed old and new table.
    # Keep the prefix equality over naturals until all replacements
    # are complete. EightPlaces bounds the disjoint sets of untouched
    # and touched rows. Fresh bounds the former, clip and top up the latter.
    untouched,done,todo = z.Ints("untouched visited pending")
    domain = z.And(untouched>=0,done>=0,todo>0,untouched+done+todo<=8,
        words(others,unseen,removed,written,new),total==others+unseen+written,
        removed<=unseen,others<=untouched*CAP,written<=done*CAP,new<=CAP,
        z.Implies(todo==1,removed==unseen))
    updated = total-removed+new
    prove("Offer prefix to full rescan",domain,z.And(
        updated==others+(unseen-removed)+(written+new),written+new<=(done+1)*CAP,
        z.Implies(todo==1,z.And(updated==others+written+new,updated<=8*CAP,updated<=MAX))))
    prove("Offer empty fill list rescan",z.And(0<=untouched,untouched<=8,
          0<=others,others<=untouched*CAP),others<=MAX)
    # The partial reserve gap and free cash telescope in touched order.
    cash,gap,lock,target = z.Ints("cash visited_gap held target")
    old_top = least(cash,gap)
    more = least(cash-old_top,target-lock)
    prove("Offer prefix of top ups",z.And(words(cash,gap,lock,target),lock<=target),
          z.And(old_top+more==least(cash,gap+target-lock),lock+more<=target))


def source_finish(tag,lines):
    # Bind table coordinates to the tap points consumed by row_induction.
    # Loads are relative to the full record, stores relative to its tail.
    at = lines.index("for finishrow in 0..8")
    for i,role in enumerate(roles(tag)):
        head = f"finish{i}"
        require(f"var {head}bits:u64 = touched{i}" in lines[:at] and
                f"let {head}index1:u64 = {head}bits % 16" in lines[at:] and
                f"{head}bits = {head}bits / 16" in lines[at:],"touch order")
        start = lines.index(f"let {head}pos:u64 = ({head}index1 - 1) * 96")
        n = 1+9*i if tag==15 else 9+16*i
        require(lines[start+1:start+5]==[
            f"let finishcalc{n+j}:u64 = load64({role}, {offset} + {head}pos)"
            for j,offset in enumerate((224,208,184,200))],"post-fill row")
        at_clear = lines.index(f"for {head}clear in 0..12")
        require(lines[at_clear+1]==f"store64(tail({role}), {head}pos + {head}clear * 8, 0)",
                "clear this row")
        count = 8 if tag==15 else 14
        require(lines[at_clear-1]==f"if finishcalc{n+count} == 1","clear result")
        # Verify each of the eight rows is rescanned in the published
        # order, regardless of whether the last touched row was erased.
        scan = lines.index(f"for {head}index in 0..8")
        for j,offset in enumerate((224,208,216)):
            part = f"{head}part{j}"
            total = f"{head}sum{j}"
            require(lines[scan+1+3*j:scan+4+3*j]==[
                f"let {part}:u64 = load64({role}, {offset} + {head}index * 96)",
                f"require {total} <= {MAX} - {part} else 34",
                f"{total} = {total} + {part}"],"published sum")
        final = 4*i if tag==15 else 1+5*i
        dest = [f"finishstate{final}",*(f"{head}sum{k}" for k in range(3))]
        require([s for s in lines if s.startswith(role+".")]==[
            f"{role}.{field} = {value}" for field,value in zip(FIELDS,dest,strict=True)],
            "published state")
        if tag==15:
            lock,mm,raw,gain,im = z.Ints("lock mm raw gain im")
            env = {n:lock,n+1:mm,n+2:raw,n+3:gain}
            code = [s.replace("finishcalc","calc") for s in lines[start+5:at_clear-1]]
            p = fragment(code,env)
            prove("15 cleared row contributes zero "+role,z.And(
                words(*env.values(),im),z.Implies(raw==0,z.And(mm==0,im==0))),z.And(
                p.ok,*p.flags,z.Implies(p[n+8]==1,z.And(lock==0,mm==0,im==0))))


def trading(project,tag,lines,reducing):
    # Both roles use precisely the same booked fills and pre-call ledger.
    # A prefix column x for a touched row contributes to the corresponding
    # table sum via row_induction. Read the cash expressions in source order.
    row,old = trade.prefix("fills"),trade.prior()
    dom = z.And(trade.invariant(row),trade.ready(row,old,reducing))
    if not reducing:
        dom = z.And(dom,trade.affords(row,old))
    inputs = {}
    for s in "TM":
        inputs["input_cap"+s] = old["free"+s]
        inputs.update({"st_"+k+s:row[v+s] for k,v in
                       zip("dfgp",("debt","release","got","paid"),strict=True)})
    at = lines.index("require input_capT >= st_dT else 107")
    pay = fragment([s.replace("finishcalc","calc") for s in lines[at:at+16]],inputs)
    targets = LABELS[tag][int(reducing)]
    checks,obligations = [], [pay.ok,words(*inputs.values())]
    for i,s in enumerate("TM"):
        x = trade.side(row,s)
        free,other,mm,im,credit,stale = [old[k+s] for k in
            ("free","other","other_mm","other_im","other_credit","stale")]
        cash = pay[4+4*i]
        # First replace all old touched rows. Only those replacements
        # get a top up. Clearing changes none of the resulting sums.
        locked_before = other+x["here"]
        lock = locked_before-x["here"]+x["kept"]
        extra = least(cash,x["mm"]-x["kept"])
        end = dict(cash=cash-extra,locked=lock+extra,mm=mm+x["mm"],im=im+x["im"])
        actual = end["cash"]+end["locked"]
        need = x["needs"]!=0
        obligations.extend((words(locked_before,lock,*end.values(),actual),
            end["locked"]<=end["mm"],
            actual+x["loss"]+x["paid"]==free+locked_before+x["realized"]+x["got"],
            z.Implies(z.Or(need,x["paid"]>x["got"]),z.And(
                stale==0,end["locked"]==end["mm"])),
            z.Implies(need,end["im"]<=actual+credit+x["credit"])))
        args = dict(here=x["here"],debt=x["debt"],released=x["release"],got=x["got"],
                    paid=x["paid"],kept=x["kept"],maintenance=x["mm"],initial=x["im"],
                    other_mm=mm,other_im=im)
        # The pre-scan also fixes the untouched portion of the incoming
        # SumsExact headers. The overwritten margins need only their
        # individual Sane bounds; they are not the post-fill margins.
        was_mm,was_im = z.Ints("old_touched_mm_"+s+" old_touched_im_"+s)
        dom = z.And(dom,was_mm>=0,was_im>=0,was_mm<=CAP*row["count"],was_im<=CAP*row["count"])
        before = dict(cash=free,locked=locked_before,mm=mm+was_mm,im=im+was_im)
        checks.append((args,before,end))
    prove(targets+" two published rows from the same fills",dom,z.And(*obligations))
    return [observe(project,"offer_state_trade",4,*check,dom,targets+" "+s)
            for s,check in zip("TM",checks,strict=True)]


def taken(project,raw):
    # Inputs at the checked arithmetic cuts of current_takeover_path.
    # One nonzero word, a taker with no previous position here and a
    # loser at the current index. UpToDate and the strict deficit imply
    # zero free loser capital. No CanTrade comparison or credit premise.
    code = [s.replace("step_","").replace("fn2_calc","calc") for s in raw]
    free,locked,initial,loser,held,total,init = z.Ints(
        "t_cash t_lock t_im l_cash l_lock l_mm l_im")
    lock,mm,im,t,i,l,j,nominal,share,credit,first,second = z.Ints(
        "old_lock old_mm old_im take_mm take_im left_mm left_im nominal share credit first second")
    dom = z.And(words(free,locked,initial,loser,held,total,init,lock,mm,im,t,i,l,j,
                      nominal,share,credit,first,second),
        lock<mm,mm<=im,im<=CAP,lock<=held,mm<=total,im<=init,
        z.Or(loser==0,lock==mm),held-lock<=total-mm,total-mm<=init-im,init-im<=7*CAP,
        locked<=initial,initial<=7*CAP,initial+im<=free+locked,
        free+locked+loser+held<=MAX,share<=lock,t<=i,i<=im,t<=mm,l<=j,j<=im,l<=mm)
    previous = dict(cash_t=free,lock_t=locked,mm_t=locked,im_t=initial,
                    cash_l=loser,lock_l=held,mm_l=total,im_l=init)
    result = []
    for long in (False,True):
        orient = z.IntVal(int(long))
        fee = fragment(code[1441:1453]+code[1499:1505]+code[1541:1547],
            {186:orient,175:nominal,181:share,"read_41":lock,"read_34":ZERO})
        e = {183:fee[183],186:orient,193:fee[193],200:fee[200],
             370:fee[193],371:fee[200],578:t if long else l,588:i if long else j,
             618:l if long else t,628:j if long else i,282:ZERO,334:ZERO,448:ZERO,461:ZERO,462:ZERO,
             663:first,678:second,750:credit,"read_32":ZERO,"read_33":ZERO,"read_34":ZERO,
             "read_39":mm,"read_40":im,"read_41":lock,"st_capL":loser,
             "st_lockL":held,"st_mmL":total,"st_imL":init,
             "st_capT":free,"st_lockT":locked,"st_mmT":locked,"st_imT":initial}
        source = (code[2914:2932]+code[3058:3076]+code[3136:3178]+code[3213:3255]+
                  code[3262:3414]+code[3501:3517])
        p = fragment(source,e)
        # Reconstruct the headers from the words that actually go to the
        # two tails, instead of taking the pre-rescan sums as the result.
        after = dict(cash_t=p[721],lock_t=locked+p[723],mm_t=locked+p[652],im_t=initial+p[653],
                     cash_l=p[715],lock_l=held-lock+p[717],mm_l=total-mm+p[668],im_l=init-im+p[669])
        label = "TakeoverText.Works one paired store "+("long" if long else "short")
        prove(label,dom,z.And(takeover.ok(fee),takeover.ok(p),words(*after.values()),
              loser==0,fee[183]==least(nominal,share),
              after["lock_t"]==p[722],after["mm_t"]==p[699],after["im_t"]==p[701],
              after["lock_l"]==p[716],after["mm_l"]==p[683],after["im_l"]==p[685],
              after["lock_l"]<=after["mm_l"],p[755]==0,
              p[717]==least(l,lock-fee[183]),p[723]==t,
              p[715]+after["lock_l"]+fee[183]==held,
              p[721]+after["lock_t"]==free+locked+fee[183]))
        args = dict(fee=fee[183],old_lock=lock,old_mm=mm,old_im=im,
                    take_mm=t,take_im=i,left_mm=l,left_im=j)
        result.append(observe(project,"offer_state_takeover",6,args,previous,after,dom,label))
    return result


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["compiler"]==CURRENT_COMPILER and build["reference"]==UPSTREAM,"offer state build")
    contracts,bindings = [],{}
    memory()
    row_induction()
    for tag,names in LABELS.items():
        key = str(tag)
        entry = inventory[key]
        raw = (project/entry["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(entry["generated"] and digest==PINS[tag][1]==entry["source_sha256"]==
                build["bindings"][key]["source"]==history["selectors"][key]["source_sha256"],
                "offer state "+key)
        source = raw.decode("ascii")
        shape(tag,source)
        lines = [s.strip() for s in source.splitlines()]
        source_finish(tag,lines)
        if tag==15:
            proofs = taken(project,lines)
        else:
            proofs = trading(project,tag,lines,False)
            if tag==11:
                proofs += trading(project,tag,lines,True)
        contracts.extend(proofs)
        bindings[key] = {"source_sha256":digest,"targets":list(names)}
    return dict(targets=[name for names in LABELS.values() for name in names],selectors=bindings,
                contracts=contracts,scope=__doc__,formal_equivalence=False,whole_call_admission=False)
