"""Trade scan and matcher payload, using the actual first pass of 11 and 23."""
from hashlib import sha256
import re

import z3 as z
from backing_invariants import MAX, prove, require, words
from current_offer_state import same
from current_takeover_admission import Guards
from current_trade_path import share, scan_flags
from source_offer import PINS


class First(Guards):
    def operand(self,name,term,row,g):
        if name=="leg_limit":
            limit,second = self.get("let",name,row)
            require(limit.line<g.line<second.line,"limit belongs to the request")
            same(limit.value,term,"same wire limit")
            return
        super().operand(name,term,row,g)

    def request(self):
        t = self.trace
        call, = t.calls
        # The request is captured before any read of a reply. All six
        # words of an order are written under the same rank test.
        for rank in range(8):
            for j,name in enumerate(("request_calc40","read_8","leg_qty","read_13",
                                     "request_calc34","request_calc18")):
                out = f"offer{rank}_{j}"
                previous = self.one("var",out).value
                same(previous,z.IntVal(0),"empty matcher word")
                for i in range(16):
                    row = (i,)
                    seq = self.one("set","offered",row)
                    assignment = self.one("set",out,row)
                    gate = z.And(seq.path,seq.before==z.IntVal(rank))
                    same(assignment.path,gate,"word at ordinal")
                    same(assignment.before,previous,"preceding words")
                    if name.startswith("request_calc"):
                        self.local(row,int(name[12:]),assignment.value,gate,"request_calc")
                    else:
                        same(assignment.value,self.get("let",name,row)[0].value,"order field "+name)
                    after = self.one("set",out,(i+1,)).before if i<15 else call["words"][6*rank+j]
                    self.merged(previous,[(gate,assignment.value)],after,"matcher request word")
                    previous = after
        x,y,b,o,q = z.Reals("long short basis open_interest contracts")
        # Raw units on opposite sides are exclusive. The maker word
        # uses a floor and the margin scan uses a ceiling on that side.
        prove("23 cut maker word fits",z.And(0<=x,0<=y,x<=MAX,y<=MAX,
              z.Or(x==0,y==0),0<=o,o<b,0<=q,q*b<=(x+y)*o),
              z.And(b>0,q<=x+y,x+y<=MAX),"QF_NRA")

    def scan(self,project):
        # Each of these blocks includes both the conversion and the
        # entire Fresh test. The 23 maker is always checked, even for an
        # ordered market. Fresh on the other sides excludes traded rows.
        tag = self.tag
        module,pin = PINS[15]
        raw = (project/(module.lower()+".root")).read_bytes()
        require(sha256(raw).hexdigest()==pin,"takeover margin derivation")
        reference = [s.strip() for s in raw.decode("ascii").splitlines()]
        blocks = ((277,0,59),(441,1,59)) if tag==11 else ((254,1,-48),(499,0,107))
        for start,role,delta in blocks:
            target = reference[196+164*role:360+164*role]
            actual = [re.sub(r"fn2_calc(\d+)",lambda m:"fn2_calc"+str(int(m[1])-delta),s)
                      for s in self.raw[start-1:start+163]]
            require(actual==target,("different Fresh equations",tag,role))
            for i in range(16):
                row = (i,)
                gate = i<self.trace.length
                if tag==11 or role==0:
                    gate = z.And(gate,self.one("let","arg0",row).value==z.IntVal(0))
                check = self.guards[start+157,row]
                same(check.path,gate,"Fresh on the correct subset")
        scan = [s.replace("fn2_calc","calc") for s in self.raw]
        fill = [s.replace("step_fn2_calc","calc") for s in self.raw]
        scan_flags(tag,scan,fill)
        share(tag,scan,True)
        for line,s in enumerate(self.raw,1):
            if not (140<=line<(722 if tag==11 else 897) and s.startswith("require ")):
                continue
            for i in range(16):
                self.check((line,(i,)),"scan")
        if tag==23:
            self.request()
        return dict(sites=sorted({self.trace.guard_sites[i][0] for i in self.bound}),
                    instances=len(self.bound),fresh_blocks=len(blocks))


def verify(tag,t,source,project):
    return First(t,source,tag).scan(project)
