"""Headline.KeepsSane: market references and record membership on 11/15/23.

Use only successful visits, not the sufficient Works/TradingWorks cases.
Compose with the occupied-slot, delayed clear and eight-byte read/write
lemmas in current_sane_link and current_offer_state. Prove that the four
actual market-key stores restore the complete key. A retained row names
a non-resolved market even if its settlement target was a free slot.
For 23 an arbitrary returned owner cannot turn the writable CPI context
into a record for this DEX or any other DEX. The same frame applies in
Reached. The account model, distinct roles, decoded field widths and
the projections outside these clauses are those of the companion checks.
"""
from hashlib import sha256

import z3 as z
from rb.bounded_paths import read_bytes, write_bytes

from backing_invariants import prove, require, words
from current_offer_state import Edges, roles, same
from current_trading import block
from source_offer import PINS


Z = z.IntVal
RADIX = 1<<64
MAGIC = int.from_bytes(b"MRET","little")


def reconstruction():
    # The source matcher reads one 32-byte field whereas reserve writes
    # four u64s. Prove their grouping under the interpreter's byte load.
    mem = z.Array("position_bytes",z.IntSort(),z.IntSort())
    at,key = z.Ints("position_base market_pubkey")
    lanes = [read_bytes(mem,at+8*j,8) for j in range(4)]
    prove("Offer market key read as four limbs",z.BoolVal(True),
          read_bytes(mem,at,32)==z.Sum([x*RADIX**j for j,x in enumerate(lanes)]),
          "QF_AUFLIA")
    key_shape = z.And(0<=key,key<RADIX**4)
    digits = [key/(RADIX**j)%RADIX for j in range(4)]
    for j,x in enumerate(digits):
        prove("Offer exact stored key limb "+str(j),key_shape,z.And(
              words(x),key/(RADIX**j)==x+RADIX*(key/(RADIX**(j+1)))))
    q = z.IntVector("key_quot",5)
    d = z.IntVector("key_limb",4)
    decomposition = z.And(key_shape,q[0]==key,words(*d),
          *(q[j]==RADIX*q[j+1]+d[j] for j in range(4)))
    prove("Offer stored key equals the named market",decomposition,
          z.And(q[4]==0,z.Sum([v*RADIX**j for j,v in enumerate(d)])==key))

    # The transient reservation is never erased until finish. Every
    # later economic write stays outside both ID and key, and so does
    # every operation on an earlier or later, distinct physical slot.
    slot,other,lane = z.Ints("slot other lane")
    base = 96*slot
    target = 96*other+8*lane
    pre = z.And(0<=slot,slot<8,0<=other,other<8,0<=lane,lane<12,
                z.Or(other!=slot,lane==0,lane>=6))
    prove("Offer identity survives all remaining non-clear stores",pre,
          z.Or(target+8<=base+8,target>=base+48))


def live_status(tag,lines):
    # Do not impose an active market on a reduction at 11 or 23.
    start = lines.index("let calc1:u64 = step_read_17 / 281474976710656")
    header = lines[start:start+7]
    if tag==15:
        gate = lines.index("require calc4 == 1 else 32",start)
        body = header+[lines[gate]]
    else:
        gate = lines.index("require calc17 == 1 else 32",start)
        body = header+lines[gate-9:gate+1]
    marker,status,pad,front,mark = z.Ints("marker status pad front mark")
    encoded = marker+status*2**32+pad*2**40+front*2**48
    # Decode before introducing the market predicates. Use Euclidean
    # quotient witnesses for the two radix cuts to avoid mixing packed
    # 64-bit literals and products of the branch flags in one query.
    word = z.Int("status_word")
    upper = status+256*pad+65536*front
    read = block(body[:3],{"step_read_17":word})
    prove("Offer actual header extraction",words(word),
          z.And(read.ok,*read.flags,read[3]==word/2**32%256))
    f = block(body[3:],{3:status,"step_read_13":mark})
    typed = z.And(words(marker,status,pad,front,mark),marker<2**32,
                  status<256,pad<256,front<65536)
    for dividend,q,r,d in ((encoded,upper,marker,2**32),(upper,pad+256*front,status,256)):
        prove("Offer status decomposition "+str(d),typed,
              z.And(dividend==q*d+r,words(dividend,q),0<=r,r<d))
        a,b,c = z.Ints("dividend quotient remainder")
        prove("Offer status unique quotient "+str(d),
              z.And(b>=0,c>=0,c<d,a==b*d+c),z.And(a/d==b,a%d==c))
    expected = status==0 if tag==15 else z.And(status<=1,mark!=0)
    prove("Offer status of a newly reserved position "+str(tag),typed,
          z.And(*f.flags,f.ok==expected,z.Implies(f.ok,status!=2)))
    return gate+1


def market_rows(tag,e,lines):
    gate_line = live_status(tag,lines)
    t = e.trace
    count = 0
    for j in range(16):
        row = (j,)
        gate = e.one("let","step_tail_0",row).path
        role = f"market[{j}]."
        entry = t.initial
        for field in ("key","number","status","marker","exchange","owner","size"):
            same(t.env[role+field],entry[role+field],"15/11/23 stable market "+field)
        packed = e.one("let","step_read_17",row)
        same(packed.path,gate,"Offer status gate")
        same(packed.value,entry[role+"marker"]+entry[role+"status"]*2**32+
             entry[role+"pad"]*2**40+entry[role+"maxFrontBps"]*2**48,
             "Offer packed market word")
        same(e.one("let","step_fn2_calc3",row).value,packed.value/2**32%256,
             "Offer actual market status")
        guard = e.guards[gate_line,row]
        same(guard.path,gate,"Offer status guard on each enabled reservation")
        a,b = guard.value.children()
        require(z.is_eq(guard.value) and (z.eq(a,Z(1)) or z.eq(b,Z(1))),"Offer live gate")
        e.local(row,4 if tag==15 else 17,b if z.eq(a,Z(1)) else a,gate)
        key = entry[role+"key"]
        for i,name in enumerate(roles(tag)):
            visits = e.writes[name][12*j:12*j+12]
            tail = e.one("let",f"step_tail_{i}",row).value
            require(t.prefix[name]==136,"Offer position table base")
            identity = [entry[role+"number"]]+[key/(RADIX**k)%RADIX for k in range(4)]
            for k,(store,want) in enumerate(zip(visits[:5],identity,strict=True)):
                same(store.path,gate,"Offer reservation gate")
                same(store.offset,tail+8*(k+1),"Offer market field")
                same(store.value,want,"Offer market identifier operand")
                same(store.after,write_bytes(store.before,store.offset,want,8),
                     "Offer actual written bytes")
                same(store.after,visits[k+1].before,"Offer ordered market identity")
            count += 1
    return count


def matcher(e,lines):
    t = e.trace
    # Check the input owner and target directly on the same CPI. There
    # is deliberately no premise about the owner on return.
    pid = t.program_id
    claimed = t.initial["context.owner"]
    matcher_key = t.initial["matcher_program.key"]
    checks = [c for c,k in zip(t.conditions,t.guard_kinds,strict=True) if k=="cpi"]
    require(len(checks)==6 and z.is_and(checks[2]),"Offer owner CPI")
    same(checks[1],claimed==matcher_key,"Offer context before call")
    require(any(z.eq(p,matcher_key!=pid) for p in checks[2].children()),
            "Offer context must be foreign on entry")
    call, = e.calls
    at = lines.index(f"require context.header == {MAGIC} else 32")+1
    gate = e.guards[at,()]
    require(call.line<gate.line and z.is_true(gate.path),"Offer header after CPI")
    header = t.env["context.header"]
    same(gate.value,header==Z(MAGIC),"Offer successful reply header")
    same(header,read_bytes(t.memory["context"],Z(-144),8),"Offer returned account data")
    require(t.prefix["context"]==144,"Offer actual reply address")

    # Identical decoding, for every possible set of bytes returned by
    # the owner. Use the low 32 bits, just as Audit.Accounts does.
    mem = z.Array("matcher_data",z.IntSort(),z.IntSort())
    pos = Z(-144)
    low,high = read_bytes(mem,pos,4),read_bytes(mem,pos+4,4)
    prove("Offer matcher header decomposition",z.BoolVal(True),
          z.And(read_bytes(mem,pos,8)==low+high*2**32,0<=low,low<2**32),"QF_AUFLIA")
    lo,hi = z.Ints("marker_lo marker_hi")
    prove("Offer matcher low marker",z.And(0<=lo,lo<2**32),
          (lo+hi*2**32)%2**32==lo)
    p,target,previous,returned,first = z.Ints("pid target previous returned first")
    size,magic = z.Ints("returned_size original_marker")
    old_size = z.Int("original_size")
    typed = z.And(*(z.And(0<=x,x<2**256) for x in (p,target,previous,returned)),
                  words(first,old_size,size,magic))
    accepted = z.And(typed,previous==target,p!=target,first==MAGIC)
    facts = []
    for length,marker in ((80,1480934480),(472,1347701581),(904,1330398800)):
        old_record = z.And(previous==p,old_size==length,magic==marker)
        new_record = z.And(returned==p,size==length,first%2**32==marker)
        facts.extend([z.Not(old_record),z.Not(new_record)])
    prove("Offer no DEX, market or portfolio at the writable matcher context",
          accepted,z.And(*facts))
    prove("Offer no typed record even after reassignment to Core",
          z.And(accepted,returned==p),z.And(*facts))


def verify(tag,t,source):
    require(tag in (11,15,23) and t.typed and t.group_size==16 and
            sha256(source.encode()).hexdigest()==PINS[tag][1],"Sane Offer source")
    lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
    e = Edges(tag,t)
    reconstruction()
    n = market_rows(tag,e,lines)
    if tag==23:
        matcher(e,lines)
    return dict(targets=["Headline.KeepsSane","Headline.StaysSane"],scope=__doc__,
                reservations=n,key_words=4*n,matcher_record_frame=tag==23,
                formal_equivalence=False,history_proved=False)
