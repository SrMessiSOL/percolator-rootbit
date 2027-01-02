"""Memory accesses and cursors on the bounded OfferCall execution.

Use the actual evaluation path of each access and the relevant earlier
guards (including the decoded group bound and owner-resume size check).
A failing explicit check does not advance the state. Every source site,
its physical iterations and each instance of the implicit predicate are
checked against this same typed trace. Ranges are zero-based, half-open
indices into Trace.conditions. They do not include economic value fits,
the validity of the CPI answer, or the explicit checks themselves.
"""
import ast
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import re

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_offer_state import Edges, roles, same
from source_offer import PINS

Z = z.IntVal
ZERO = Z(0)
ACCESS = re.compile(r"\b(load8|load16|load32|load64|wire8|wire64|key_matches|is_zero|store64)\(")
BEFORE = dict(weight=16**7,touched0=16**7-1,touched1=16**7-1)


def fit(v):
    return z.And(v>=0,v<1<<64)


def intervals(indices):
    result = []
    for n in sorted(indices):
        if result and n==result[-1][1]:
            result[-1][1] += 1
        else:
            result.append([n,n+1])
    return result


def access(line):
    if line.startswith("require "):
        line = line[8:].rsplit(" else ",1)[0]
    elif line.startswith("if "):
        line = line[3:]
    elif " = " in line:
        line = line.split(" = ",1)[1]
    node = ast.parse(line,mode="eval")
    call, = [n for n in ast.walk(node) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name)
             and ACCESS.fullmatch(n.func.id+"(")]
    op = call.func.id
    if op.startswith("wire"):
        return op,"wire",ast.unparse(call.args[0]),int(op[4:])//8
    if op=="store64":
        role = call.args[0].args[0].id
        width = 8
    else:
        role = call.args[0].id
        width = (32 if op=="key_matches" else call.args[2].value if op=="is_zero"
                 else int(op[4:])//8)
    return op,role,ast.unparse(call.args[1]),width


def body(cond):
    return cond.arg(1) if z.is_implies(cond) else cond


def path(cond):
    return cond.arg(0) if z.is_implies(cond) else z.BoolVal(True)


def contains(condition,test):
    return z.eq(condition,test) or (z.is_and(condition) and
                                   any(contains(x,test) for x in condition.children()))


class Bounds(Edges):
    def __init__(self,tag,t,source):
        super().__init__(tag,t)
        require(sha256(source.encode("ascii")).hexdigest()==PINS[tag][1],"offer bounds source")
        self.source = [""]+[s.strip() for s in source.splitlines()]
        self.stride = 8 if tag==15 else 18
        self.sites = defaultdict(list)
        self.by_site = defaultdict(dict)
        self.exits = defaultdict(list)
        self.established = {}
        self.checked_schema = set()
        self.rows = Counter()
        self.summary = Counter()
        for pos,((line,loops),condition) in enumerate(zip(t.guard_sites,t.conditions,strict=True)):
            key = line,tuple(loops)
            self.sites[key].append(pos)
            self.by_site[key][body(condition).get_id()] = pos
        for (_,loops),event in self.guards.items():
            self.exits[loops,event.value.get_id()].append(event)
        require(t.group_size==16 and t.typed,"expected bounded group trace")

    def check_at(self,line,loops,category,lemma,domain,goals,sub,gate=None):
        # Instantiate a small universal theorem on the actual operands.
        # Never substitute into or simplify the entire accumulated trace.
        form = z.And(*goals)
        key = (domain.sexpr(),form.sexpr())
        if key not in self.checked_schema:
            prove(f"Offer {self.tag} {lemma}",domain,form)
            self.checked_schema.add(key)
        conditions = []
        for goal in goals:
            actual = z.substitute(goal,*sub) if sub else goal
            pos = self.by_site[line,loops].get(actual.get_id())
            require(pos is not None,("different implicit guard",self.tag,line,loops,category,lemma))
            cond = self.trace.conditions[pos]
            same(body(cond),actual,"implicit guard instance")
            if gate is not None:
                same(path(cond),gate,"implicit guard path")
            if pos not in self.established:
                self.established[pos] = category
                self.summary[category] += 1
            conditions.append(cond)
        return conditions[-1]

    def prior_guard(self,expr,loops,line):
        options = self.exits[loops,expr.get_id()]
        prior = [e for e in options if e.line<line and z.eq(e.value,expr)]
        require(prior,("missing earlier guard",self.tag,line,loops))
        return prior[-1]

    def earlier(self,expr,loops,line,gate):
        e = self.prior_guard(expr,loops,line)
        require(z.is_true(e.path) or contains(gate,e.path),"guard not on access path")
        return e

    def layout(self):
        t = self.trace
        for role in roles(self.tag):
            require(t.prefix[role]==136,"decoded portfolio layout")
            size = t.initial[role+".size"]
            same(size,t.env[role+".size"],"portfolio resize")
            line = self.source.index(f"require data_len({role}) == 904 else 32")
            same(self.guards[line,()].value,size==Z(904),"portfolio guard")
        require(any(z.eq(cond,t.length<=16) for cond in t.conditions[:t.setup]),"ABI group bound")
        n = z.Int("group_length")
        target = self.source.index(f"require wire_len() >= 1 + len({t.group_name}) * {self.stride} else 50")
        self.wire_guard = self.guards[target,()]
        same(self.wire_guard.value,t.wire_len>=Z(1)+t.length*self.stride,"wire cap")
        self.check_at(target,(),"address_arithmetic","wire length",z.And(0<=n,n<=16),
            (fit(n*self.stride),fit(Z(1)+n*self.stride)),[(n,t.length)])
        if self.tag==23:
            require(t.prefix["context"]==144 and len(self.calls)==1,"owner reply layout")
            self.invoke = self.calls[0]
            size = t.env["context.size"]
            self.reply_size = next(i for i in self.sites[self.invoke.line,()]
                if contains(t.conditions[i],size>=t.prefix['context']))

    def count(self):
        # Every active market visits the first scan exactly once. The
        # second scan uses the *same* gate, even for partial matcher fills.
        t = self.trace
        zero = self.one("var","offered").value
        same(zero,ZERO,"empty filtered vector")
        w = self.one("var","weight").value
        same(w,Z(1),"first place weight")
        hit = {k:self.one("var",k).value for k in BEFORE}
        for name in ("touched0","touched1"):
            same(hit[name],ZERO,"empty place digits")
        # The inductive state after k positive rows is offered=k,
        # weight=16^k and both encoded prefixes strictly below weight.
        # This is an invariant on the two loops zipped by wire index.
        # A skipped visit leaves all four registers unchanged.
        digit,prior = z.Ints("place encoded")
        for k in range(8):
            weight = 16**k
            new = prior+weight*(digit+1)
            prove(f"Offer {self.tag} paired cursor induction {k}",
                  z.And(0<=prior,prior<weight,0<=digit,digit<8),
                  z.And(weight<=BEFORE["weight"],prior<=BEFORE["touched0"],
                        new>=0,new<weight*16,weight*16==16**(k+1),weight*16<=MAX))
        n,b,p,r = z.Ints("offered weight slot previous_digits")
        for i in range(16):
            loops = (i,)
            offered = self.one("set","offered",loops)
            gate = z.And(i<t.length,self.one("let","arg0",loops).value!=ZERO)
            same(offered.path,gate,"offer branch")
            self.earlier(offered.before<Z(8),loops,offered.line,gate)
            if i==0:
                same(offered.before,zero,"first offer")
            after = self.one("set","offered",(i+1,)).before if i<15 else t.env["offered"]
            self.merged(offered.before,[(gate,offered.value)],after,"filtered length")
            same(offered.value,offered.before+1,"increment offered")
            self.check_at(offered.line,loops,"cursor","offer count",z.And(n>=0,n<8),
                          [fit(n+1)],[(n,offered.before)],gate)
            weight = self.one("set","weight",loops)
            same(weight.path,gate,"weight branch")
            same(weight.value,weight.before*16,"weight step")
            self.check_at(weight.line,loops,"cursor","weight",z.And(b>=1,b<=16**7),
                          [fit(b*16)],[(b,weight.before)],gate)
            for name in BEFORE:
                event = self.one("set",name,loops)
                same(event.before,hit[name],"digit prefix")
                same(event.path,gate,"paired digit condition")
                following = self.one("set",name,(i+1,)).before if i<15 else t.env[name]
                self.merged(hit[name],[(gate,event.value)],following,name+" history")
                hit[name] = following
                if name=="weight":
                    continue
                place = self.one("let","offset"+name[-1],loops).value.arg(0)
                self.earlier(place<Z(8),loops,event.line,gate)
                same(event.value,event.before+weight.before*(place+1),"digit append")
                self.check_at(event.line,loops,"cursor","touch",
                    z.And(b>=1,b<=16**7,r>=0,r<b,p>=0,p<8),
                    [fit(p+1),fit(b*(p+1)),fit(r+b*(p+1))],
                    [(p,place),(b,weight.before),(r,event.before)],gate)
        # used counts at most eight slots. covered makes at most one
        # increment per physical (market,slot) pair, even before using
        # the lookup's stronger first-match theorem.
        for h in range(2):
            for key,lengths in (("used",(8,)),("covered",(16,8))):
                name = key+str(h)
                same(self.one("var",name).value,ZERO,"empty counter")
                sequence = [self.one("set",name,idx) for idx in product(*map(range,lengths))]
                for j,event in enumerate(sequence):
                    same(event.value,event.before+1,"table count")
                    self.check_at(event.line,tuple(event.loops),"cursor","visited slots",
                        z.And(n>=0,n<128),[fit(n+1)],[(n,event.before)],event.path)
                    # A nested search may add one extra iteration guard
                    # at its boundary. The event path includes it.
                    if j==0:
                        same(event.before,ZERO,"initial table count")
                    after = sequence[j+1].before if j+1<len(sequence) else t.env[name]
                    active = None
                    if key=="covered":
                        active = (j//8)<t.length
                        if j%8==7:
                            require(z.is_app_of(after,z.Z3_OP_ITE),"market count join")
                            same(after.arg(0),active,"market enabled")
                            same(after.arg(2),sequence[j-7].before,"inactive count")
                            after = after.arg(1)
                    self.merged(event.before,[(event.path,event.value)],after,name+" count",active)


    def reply(self):
        t = self.trace
        n,c,v = z.Ints("offered consumed nonce")
        size = t.env["offered"]
        require(len(t.calls)==1 and len(t.calls[0]["words"])==48,"eight six-word offers")
        request = t.calls[0]
        head = self.one("let","head")
        count = self.one("let","words")
        same(head.value,Z(2)+size*256,"encoded head")
        same(count.value,size*6,"offer payload words")
        same(request["count"],count.value,"actual request amount")
        same(request["fixed"][0],head.value,"actual request header")
        nonce = self.one("set","nonce")
        same(nonce.before,ZERO,"nonce wraps to zero")
        previous = t.initial["context.nonce"]
        same(nonce.path,previous!=Z(MAX),"nonce increment condition")
        same(nonce.value,previous+1,"nonce successor")
        self.merged(nonce.before,[(nonce.path,nonce.value)],request["fixed"][1],"request number")
        self.check_at(nonce.line,(),"cursor","nonce",z.And(v>=0,v<MAX),
                      [fit(v+1)],[(v,previous)],nonce.path)
        valid = z.And(n>=0,n<=8)
        self.check_at(head.line,(),"cursor","request header",valid,
                      [fit(n*256),fit(Z(2)+n*256)],[(n,size)])
        self.check_at(count.line,(),"cursor","request words",valid,[fit(n*6)],[(n,size)])
        self.check_at(self.invoke.line,(),"cursor","matcher payload",z.And(valid,words(v)),
            [z.And(n*6>=0,n*6<=48),fit(Z(2)+n*256),fit(v)],
            [(n,size),(v,request["fixed"][1])])
        # The quote cursor starts at zero and increments on precisely the
        # same subsequence that built the request. The CPI cannot supply
        # a different number or move the read cursor.
        before = self.one("var","consumed").value
        same(before,ZERO,"first answer")
        for i in range(16):
            loops = (i,)
            step = self.one("set","consumed",loops)
            quote = self.one("let","quote_at",loops)
            offered = self.one("set","offered",loops)
            same(step.before,before,"consumed input")
            same(step.path,offered.path,"same request and answer row")
            same(step.before,offered.before,"same positive prefix")
            same(step.value,step.before+1,"advance cursor")
            same(quote.value,Z(16)+step.before*16,"price offset")
            same(quote.path,step.path,"consumption condition")
            self.earlier(step.before<size,loops,quote.line,step.path)
            domain = z.And(valid,c>=0,c<n)
            self.check_at(quote.line,loops,"cursor","quote offset",domain,
                          [fit(c*16),fit(Z(16)+c*16)],[(c,before)],step.path)
            self.check_at(step.line,loops,"cursor","next answer",domain,
                          [fit(c+1)],[(c,before)],step.path)
            after = self.one("set","consumed",(i+1,)).before if i<15 else t.env["consumed"]
            self.merged(before,[(step.path,step.value)],after,"consumed merge")
            before = after
        same(before,size,"all provided answers consumed")

    def digit(self,h,loops):
        name = "finish"+str(h)
        start = self.one("var",name+"bits").value
        same(start,self.trace.env["touched"+str(h)],"touch cursor start")
        digit = self.one("let",name+"index1",loops)
        pos = self.one("let",name+"pos",loops)
        step = self.one("set",name+"bits",loops)
        i, = loops
        prior = start if i==0 else self.one("set",name+"bits",(i-1,)).value
        same(step.before,prior,"touch cursor")
        same(digit.value,prior%16,"digit extraction")
        same(step.value,prior/16,"cursor shift")
        same(pos.path,digit.value!=ZERO,"nonzero digit")
        self.earlier(digit.value<=Z(8),loops,pos.line,pos.path)
        same(pos.value,(digit.value-1)*96,"position offset")
        v,d = z.Ints("digits digit")
        for event,term in ((digit,v%16),(step,v/16)):
            self.check_at(event.line,loops,"cursor","touch digit",words(v),
                [Z(16)>ZERO,fit(term)],[(v,prior)],event.path)
        self.check_at(pos.line,loops,"cursor","finish slot",z.And(d>=1,d<=8),
            [fit(d-1),fit((d-1)*96)],[(d,digit.value)],pos.path)

    def offsets(self):
        # Account offsets produced outside the load/store lines have
        # their own implicit guards. The sentinel 8 is legal until used.
        t = self.trace
        p = z.Int("slot")
        for e in t.events:
            if e.op!="let":
                continue
            loops = tuple(e.loops)
            if e.name=="at_row":
                idx = Z(loops[-1])
                same(e.value,Z(136)+idx*96,"position search")
                self.check_at(e.line,loops,"address_arithmetic","search row",
                    z.And(0<=p,p<8),[fit(p*96),fit(Z(136)+p*96)],[(p,idx)],e.path)
            elif e.name in ("row0","row1"):
                idx = e.value.arg(1).arg(0)
                same(e.value,Z(136)+idx*96,"row base or sentinel")
                self.check_at(e.line,loops,"address_arithmetic","scan row",
                    z.And(0<=p,p<=8),[fit(p),fit(p*96),fit(Z(136)+p*96)],[(p,idx)],e.path)
            elif e.name in ("step_tail_0","step_tail_1","offset0","offset1"):
                idx = e.value.arg(0)
                self.earlier(idx<Z(8),loops,e.line,e.path)
                same(e.value,idx*96,"selected row")
                self.check_at(e.line,loops,"address_arithmetic","fill position",z.And(0<=p,p<8),
                    [fit(p*96)],[(p,idx)],e.path)
            elif e.name in ("step_row_0","step_row_1"):
                tail = self.one("let","step_tail_"+e.name[-1],loops)
                self.earlier(tail.value<=Z(672),loops,e.line,e.path)
                self.check_at(e.line-1,loops,"address_arithmetic","tail alignment",
                    z.And(0<=p,p<=672),[Z(96)>ZERO,fit(p%96)],[(p,tail.value)],e.path)
                same(e.value,Z(136)+tail.value,"selected prefix")
                self.check_at(e.line,loops,"address_arithmetic","portfolio prefix",z.And(0<=p,p<=672),
                    [fit(Z(136)+p)],[(p,tail.value)],e.path)
        # All search assignments are either sentinel initialization or
        # an index of the eight-place loop. Any if-merge preserves that
        # interval, also in an absent or disabled row.
        for h in (0,1):
            for i in range(16):
                same(self.one("var","idx"+str(h),(i,)).value,Z(8),"absent position")
                for j in range(8):
                    same(self.one("set","idx"+str(h),(i,j)).value,Z(j),"bounded found index")
            for j in range(8):
                self.digit(h,(j,))


    def memory(self,line,loops,op,role,addr,width):
        t = self.trace
        slot,cap,index,n = z.Ints("slot size nested count")
        facts,ops,sub = [],[],[]
        required_path = []
        tail = op=="store64"
        if role=="wire":
            m = re.fullmatch(r"1 \+ (?:market_index|fill_index) \* (\d+)(?: \+ (\d+))?",addr)
            require(m and int(m[1])==self.stride and self.wire_guard.line<line,"instruction stride")
            facts += [n>=0,n<=16,slot>=0,slot<n,cap>=1+n*self.stride]
            sub += [(n,t.length),(cap,t.wire_len),(slot,Z(loops[0]))]
            required_path.append(loops[0]<t.length)
            off = Z(1)+slot*self.stride
            ops += [fit(slot*self.stride),fit(off)]
            if m[2] is not None:
                off = off+int(m[2])
                ops.append(fit(off))
        elif role=="context":
            # The owner call may resize the account. The bound here
            # uses the returned size, not the previous header.
            require(op=="load64" and addr in ("quote_at","quote_at + 8"),"answer address")
            require(self.invoke.line<line,"answer must be post-CPI")
            step = self.one("set","consumed",loops)
            facts += [0<=slot,slot<8,cap>=144]
            sub += [(slot,step.before),(cap,t.env["context.size"])]
            required_path.append(step.path)
            off = Z(16)+slot*16
            if addr.endswith(" + 8"):
                off = off+8
                ops.append(fit(off))
        else:
            require(role in roles(self.tag),"unknown table")
            require(self.source.index(f"require data_len({role}) == 904 else 32")<line,"table size")
            h = roles(self.tag).index(role)
            sub.append((cap,t.env[role+".size"]))
            facts.append(cap==904)
            if addr.isdecimal():
                require(not tail,"unindexed tail")
                off = Z(int(addr))
            elif addr=="136 + slot_no * 96":
                sub.append((slot,Z(loops[0])))
                facts += [slot>=0,slot<8]
                off = Z(136)+slot*96
                ops += [fit(slot*96),fit(off)]
            elif m:=re.fullmatch(r"at_row(?: \+ (\d+))?",addr):
                sub.append((slot,Z(loops[-1])))
                facts += [slot>=0,slot<8]
                off = Z(136)+slot*96
                if m[1]:
                    off = off+int(m[1])
                    ops.append(fit(off))
            elif m:=re.fullmatch(fr"(row{h}|step_row_{h}|offset{h}|step_tail_{h}) \+ (\d+)",addr):
                key = m[1]
                base = self.one("let",key,loops)
                require(base.line<line,"row order")
                is_tail = key.startswith(("offset","step_tail_"))
                require(is_tail==tail,"different address space")
                if key=="row"+str(h):
                    chosen = base.value.arg(1).arg(0)
                    required_path.append(chosen<Z(8))
                elif is_tail:
                    chosen = base.value.arg(0)
                    required_path.append(base.path)
                else:
                    chosen = self.one("let",f"step_tail_{h}",loops).value.arg(0)
                    required_path.append(base.path)
                sub.append((slot,chosen))
                facts += [slot>=0,slot<8]
                start = slot*96 if tail else Z(136)+slot*96
                off = start+int(m[2])
                ops.append(fit(off))
            elif m:=re.fullmatch(fr"(\d+) \+ finish{h}index \* 96",addr):
                sub.append((slot,Z(loops[0])))
                facts += [slot>=0,slot<8]
                off = Z(int(m[1]))+slot*96
                ops += [fit(slot*96),fit(off)]
            else:
                pos = self.one("let",f"finish{h}pos",(loops[0],))
                sub.append((slot,pos.value))
                facts += [slot>=0,slot<=672]
                required_path.append(pos.path)
                if m:=re.fullmatch(fr"(\d+) \+ finish{h}pos",addr):
                    require(not tail,"top-up load address")
                    off = Z(int(m[1]))+slot
                elif addr==f"finish{h}pos + 88":
                    require(tail,"lock address")
                    off = slot+88
                else:
                    require(tail and addr==f"finish{h}pos + finish{h}clear * 8",
                            ("unknown offer memory operand",line,addr))
                    sub.append((index,Z(loops[1])))
                    facts += [index>=0,index<12]
                    off = slot+index*8
                    ops.append(fit(index*8))
                ops.append(fit(off))
        # The matching arithmetic guards must all be on the same path
        # as this very access. Do not silently accept a similar check in
        # a different iteration or after the use.
        extent = cap-136 if tail else cap
        test = z.And(off>=0,off+width<=extent)
        dom = z.And(*facts)
        cond = self.check_at(line,loops,"access",op+" "+addr,dom,[test],sub)
        gate = path(cond)
        for predicate in required_path:
            require(contains(gate,predicate),("disabled access",line,loops))
        if ops:
            self.check_at(line,loops,"address_arithmetic","offset "+addr,dom,ops,sub,gate)
        if role=="context":
            require(self.reply_size<self.by_site[line,loops][body(cond).get_id()],"late reply bound")
        self.rows[line] += 1

    def run(self):
        self.layout()
        self.count()
        if self.tag==23:
            self.reply()
        self.offsets()
        # Require the full Cartesian expansion for every source access,
        # even when the corresponding branch may be disabled.
        stack = []
        for line,s in enumerate(self.source):
            if s=="done":
                stack.pop()
                continue
            if s.startswith("for "):
                limit = s.split("..",1)[1]
                stack.append(16 if limit.startswith("len(") else int(limit))
            if not ACCESS.search(s):
                continue
            op,role,addr,width = access(s)
            for loops in product(*map(range,stack)):
                self.memory(line,loops,op,role,addr,width)
        require(not stack and sum(self.rows.values())==self.summary["access"],"unaccounted access")
        return dict(selector=self.tag,source_sha256=PINS[self.tag][1],
                    condition_ranges=intervals(self.established),before_fill=BEFORE,
                    proved_conditions=len(self.established),by_kind=dict(self.summary),
                    access_sites={str(k):v for k,v in sorted(self.rows.items())},
                    merge_checks=self.cut_count,universal_schemas=len(self.checked_schema),
                    scope=__doc__,formal_equivalence=False)


def verify(tag,t,source):
    text = source.decode("ascii") if isinstance(source,bytes) else source
    return Bounds(int(tag),t,text).run()
