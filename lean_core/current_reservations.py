"""Ordered market lookup at both typed searches and the actual writes.

Use Passed and Sane on the original tables. Compare the instantiated
conclusions, including path conditions, with the unrolled guards. The
entry rank is a proof variable, never a new runtime input. The later
search uses the array after the previous enabled writer. The induction
keeps rows reserved until finish irrespective of their economic result.
"""
import z3 as z

from rb.bounded_paths import read_bytes, write_bytes
from backing_invariants import MAX, prove, require
from current_offer_state import LABELS, roles, same
from current_offer_traversal import Walk, EMPTY, hit_step, spare_step, bit

Z = z.IntVal


class Search:
    def __init__(self):
        self.active = z.Bool("apply_order")
        self.n,self.k = z.Ints("market_number market_address")
        self.used,self.ids,self.keys = [z.IntVector(p,8) for p in ("live","number","key")]
        hit,free = EMPTY,EMPTY
        self.key_checks = []
        for j,(v,n,k) in enumerate(zip(self.used,self.ids,self.keys,strict=True)):
            busy = v!=Z(0)
            first = z.And(z.And(z.And(self.active,busy),n==self.n),hit==EMPTY)
            self.key_checks.append((first,bit(k==self.k)==Z(1)))
            hit = hit_step(hit,busy,n==self.n,j)
            free = spare_step(free,busy,j)
        self.hit = hit
        self.slot = z.If(hit==EMPTY,free,hit)
        self.offset = self.slot*96

    def induction(self):
        index,n = z.Ints("index count")
        rank = z.IntVector("row_rank",8)
        original = z.IntVector("input_rank",8)
        # An inserted rank was free originally. The other positions
        # keep their rank until finish, even if the side changes.
        def distinct(col):
            return z.And(*(z.Or(a<0,a!=b) for i,a in enumerate(col) for b in col[:i]))
        def live(col):
            return z.Sum(*(bit(r>=0) for r in col))
        def hits(col):
            return z.Sum(*(bit(r==index) for r in col))
        scope = [self.active,0<=index,index<n,n<=16,distinct(rank)]
        for j,(o,r,v,num,key) in enumerate(zip(original,rank,self.used,self.ids,self.keys,strict=True)):
            # Passed gives this association in the empty prefix.
            scope.extend([-1<=o,o<n,-1<=r,r<n,z.Or(r==o,z.And(o==-1,0<=r,r<index)),
                (v!=0)==(r>=0),z.Implies(r>=0,(num==self.n)==(r==index)),
                z.Implies(r==index,key==self.k)])
        before = z.And(*scope)
        prove("Reservation lookup from prefix",before,z.And(
            *(z.Implies(p,q) for p,q in self.key_checks),
            (self.hit==8)==(hits(original)==0),hits(rank)==hits(original),
            *(z.Implies(o==index,self.hit==j) for j,o in enumerate(original))),
            timeout_ms=60_000)
        # EightPlaces bounds the original union, including current
        # and future misses. A takeover has just one requested market.
        remaining = z.Int("places_still_needed")
        need = bit(hits(original)==0)
        capacity = z.And(before,remaining>=need,live(rank)+remaining<=8)
        slot = self.slot
        chosen = z.And(0<=slot,slot<8,self.offset<=672,self.offset%96==0,
                *(z.Implies(slot==j,z.And(r==z.If(need==1,-1,index),original[j]==r))
                  for j,r in enumerate(rank)),
                *(z.Implies(r==index,slot==j) for j,r in enumerate(rank)))
        prove("Reservation address reads original data or zero",capacity,chosen,timeout_ms=60_000)
        at = z.Int("writer_slot")
        # Eliminate the lookup expression at its proved postcondition.
        fresh = z.Int("fresh")
        premise = z.And(0<=index,index<n,n<=16,0<=at,at<8,distinct(rank),
              z.Or(fresh==0,fresh==1),live(rank)+remaining<=8,remaining>=fresh,
              *(z.And(-1<=o,o<n,-1<=r,r<n,z.Or(r==o,z.And(o==-1,0<=r,r<index)),
                z.Implies(at==j,r==z.If(fresh==1,-1,index)),
                z.Implies(r==index,at==j)) for j,(r,o) in enumerate(zip(rank,original))))
        after = [z.If(at==j,index,r) for j,r in enumerate(rank)]
        prove("Reservation preserves the table for every later rank",premise,z.And(
            distinct(after),live(after)==live(rank)+fresh,
            live(after)+remaining-fresh<=8,remaining-fresh>=0,
            *(z.Or(r==o,z.And(o==-1,0<=r,r<index+1)) for r,o in zip(after,original))),
            timeout_ms=60_000)

    def apply(self,e,h,role,i,second):
        pos = (i,)
        w = e.writes[role][12*i:12*i+12]
        mem = w[0].before if second else e.trace.entry_memory[role]
        gate = i<e.trace.length
        if second:
            gate = z.And(gate,e.one("let","arg0",pos).value!=Z(0))
        inputs = e.trace.initial
        env = [(self.active,gate),(self.n,inputs[f"market[{i}].number"]),
               (self.k,inputs[f"market[{i}].key"])]
        for j in range(8):
            base = Z(136)+Z(j)*96
            env.extend([(self.used[j],read_bytes(mem,base-136,1)),
                        (self.ids[j],read_bytes(mem,base+8-136,8)),
                        (self.keys[j],read_bytes(mem,base+16-136,32))])
        def sub(x):
            return z.substitute(x,*env)
        for j,(p,q) in enumerate(self.key_checks):
            e.check(f"key_matches({role}, at_row + 16, market) == 1",
                    sub(q),(i,j),sub(p),int(second))
        if not second:
            same(e.one("let","row"+h,pos).value,sub(Z(136)+self.hit*96),"scan at matched rank")
            return
        for occurrence in range(2):
            e.check("place"+h+" < 8",sub(self.slot<EMPTY),pos,gate,occurrence)
        e.check("step_tail_"+h+" <= 672",sub(self.offset<=Z(672)),pos,gate)
        e.check("step_tail_"+h+" % 96 == 0",sub(self.offset%96==Z(0)),pos,gate)
        offset = sub(self.offset)
        same(e.one("let","step_tail_"+h,pos).value,offset,"reservation on searched array")
        for event,n in zip(w,(8,16,24,32,40,0,48,56,64,72,80,88),strict=True):
            same(event.path,gate,"conditional reservation")
            require(z.eq(event.offset,offset+n) or (n==0 and z.eq(event.offset,offset)),
                    "reservation address")
            same(event.after,write_bytes(event.before,event.offset,event.value,8),
                 "reservation writes actual bytes")
        active_flag(e,pos,gate,w[5].value,4+int(h))


def active_flag(e,pos,gate,flag,num):
    prefix = f"step_fn{num}_calc"
    def arms(suffix,a,b):
        x,y = e.get("set",prefix+str(suffix),pos)
        same(x.value,a,"live flag then")
        same(y.value,b,"live flag else")
        require(z.is_and(x.path),"missing flag branch")
        cond = x.path.arg(1)
        same(x.path,z.And(gate,cond),"enabled flag")
        same(y.path,z.And(gate,z.Not(cond)),"complementary flag")
        return cond
    arms(2,Z(512),Z(0))
    carry = e.get("set",prefix+"4",pos)[1].value
    e.local(pos,2,carry,gate,prefix)
    arms(4,Z(256),carry)
    encoded = e.get("set",prefix+"5",pos)[0].value.arg(1)
    e.local(pos,4,encoded,gate,prefix)
    test = arms(5,Z(1)+encoded,Z(1)-(Z(MAX)-encoded)-Z(1))
    same(test,Z(1)<=Z(MAX)-encoded,"live flag wrapping predicate")
    e.local(pos,5,flag,gate,prefix)


def verify(tag,t,source):
    e = Walk(tag,t,source)
    s = Search()
    s.induction()
    a,b = z.Bools("first_side second_side")
    word = z.If(a,256,z.If(b,512,0))
    prove("Reservation nonzero active byte even on a closing fill",z.BoolVal(True),
          z.And(1<=MAX-word,(1+word)%256==1))
    for j,role in enumerate(roles(tag)):
        for i in range(16):
            s.apply(e,str(j),role,i,False)
            s.apply(e,str(j),role,i,True)
    require(len(e.bound)==2*16*(16+4),"incomplete slot induction")
    return dict(targets=list(LABELS[tag]),instances=len(e.bound),scope=__doc__,
                formal_equivalence=False)
