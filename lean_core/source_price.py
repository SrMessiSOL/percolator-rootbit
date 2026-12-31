"""Scoped source obligations for Audit.Cranks.Price and Audit.Funding.

Use the signed handler emitted by the combined CLI project. The loader
supplies the exact 9-byte message, two distinct roles, ownership, a writable
472-byte market, a working clock and enough compute. Signature, key, marker
and rent checks are symbolic. Every source term is parsed independently.
All-state claims cover the admission prefix, write frame, mark, slot and
event. Full admission and all seven resulting words are checked only on
the explicitly parameterized families below. Other funding configurations,
arbitrary correlated position sizes, global Sane, failure precedence,
compilation, and the linked runtime are outside the claim.
"""
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from source_market import CheckedSource, ID, MAX, fits, prove, require

CENTER = 1<<62
PRICE_LIMIT = 10**12
WINDOW = 720000
MARK = 7200000
UNIT = 7200000000000
WRITES = {("market",n,8) for n in (280,288,304,312,424,432,448)}


def integer(x):
    return z.IntVal(x) if type(x) is int else x


class Price(CheckedSource):
    """Nested checked arithmetic with zero-extended casts and path guards."""
    def __init__(self,text,fixed=None,price=None,slot=None):
        lines = [v for raw in text.splitlines() if (v:=raw.split("#",1)[0].strip())]
        super().__init__("\n".join(lines[:5]+["log64(0, 0, 0, 0, 0)","accept"]))
        require(self.roles==[("market",("mut","owned"),472),("authority",("signer",),0)] and
                self.size==9 and set(self.ix)=={(0,1),(1,8)},"unsupported signed ABI")
        self.domain.append(self.meta["market"]["key"]!=self.meta["authority"]["key"])
        self.signed = z.Bool("signed")
        self.guard(self.signed)
        for offset,value in (fixed or {}).items():
            key = ("market",offset,8)
            require(key in self.before,"bad specialization")
            self.before[key] = self.after[key] = integer(value)
            self.domain.append(fits(integer(value),8))
        if price is not None:
            self.ix[1,8] = self.env["value"] = integer(price)
            self.domain.append(fits(self.ix[1,8],8))
        if slot is not None:
            self.clock = integer(slot)
            self.domain.append(fits(self.clock,8))
        self.widths = {k:w for k,w in (("tag",1),("value",8))}
        self.prefix = None
        frames = []
        mutable = set()
        for line in lines[5:-2]:
            if line.startswith("if "):
                cond = self.expr(line[3:])
                require(z.is_bool(cond),line)
                frames.append((self.path,cond,False,set(self.env)))
                self.path = z.simplify(z.And(self.path,cond))
            elif line in ("else","end"):
                require(frames,line)
                outer,cond,other,visible = frames.pop()
                for k in self.env.keys()-visible:
                    del self.env[k],self.widths[k]
                    mutable.discard(k)
                self.path = outer
                if line=="else":
                    require(not other,"duplicated else")
                    frames.append((outer,cond,True,visible))
                    self.path = z.simplify(z.And(outer,z.Not(cond)))
            elif m:=re.fullmatch(r"require (.+) else (\d+)",line):
                self.guard(self.expr(m[1]))
                if int(m[2])==103:
                    require(self.prefix is None and not frames,"ambiguous price precondition")
                    self.prefix = z.simplify(z.And(*self.constraints))
            elif m:=re.fullmatch(fr"(let|var) ({ID}):(u64|u128) = (.+)",line):
                name,w = m[2],int(m[3][1:])//8
                require(name not in self.env,"shadowed binding")
                value = self.expr(m[4])
                self.guard(fits(value,w))
                self.env[name],self.widths[name] = value,w
                if m[1]=="var":
                    mutable.add(name)
            elif m:=re.fullmatch(fr"({ID}) = (.+)",line):
                name = m[1]
                require(name in mutable,"unknown mutable")
                value = self.expr(m[2])
                self.guard(fits(value,self.widths[name]))
                self.env[name] = z.simplify(z.If(self.path,value,self.env[name]))
            elif m:=re.fullmatch(fr"(market\.{ID}) = (.+)",line):
                require(not frames,"conditional store")
                self.store(self.refs[m[1]],self.expr(m[2]))
            else:
                raise ValueError("unhandled statement "+line)
        event = re.fullmatch(r"log64\((.+)\)",lines[-2])
        require(not frames and event and lines[-1]=="accept" and self.prefix is not None,"bad exit")
        self.event = [self.expr(v.strip()) for v in event[1].split(",")]
        for x in self.event:
            self.guard(fits(x,8))
        self.ok = z.simplify(z.And(*self.constraints))
        require(self.written==WRITES,"unexpected field writes")

    def guard(self,value):
        value = z.simplify(z.Implies(self.path,value))
        if not z.is_true(value):
            self.constraints.append(value)

    def read(self,node):
        return self.typed(node)[0]

    def typed(self,node):
        if isinstance(node,ast.Name):
            return self.env[node.id],self.widths[node.id]
        if isinstance(node,ast.Constant) and type(node.value) is int and 0<=node.value<2**128:
            return z.IntVal(node.value),8 if node.value<=MAX else 16
        if isinstance(node,ast.Attribute) and isinstance(node.value,ast.Name):
            role = node.value.id
            if node.attr in self.meta[role]:
                return self.meta[role][node.attr],32 if node.attr=="key" else 8
            key = self.refs[role+"."+node.attr]
            return self.after[key],key[2]
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and not node.keywords:
            name = node.func.id
            if name=="clock_slot" and not node.args:
                return self.clock,8
            require(name in ("u64","u128") and len(node.args)==1,"unsupported cast")
            value,w = self.read(node.args[0]),int(name[1:])//8
            self.guard(fits(value,w))
            return value,w
        if isinstance(node,ast.Compare) and len(node.ops)==1:
            x,y = self.read(node.left),self.read(node.comparators[0])
            comparison = {ast.Lt:x<y,ast.LtE:x<=y,ast.Gt:x>y,ast.GtE:x>=y,ast.Eq:x==y,ast.NotEq:x!=y}
            return z.simplify(comparison[type(node.ops[0])]),0
        if isinstance(node,ast.BinOp):
            x,a = self.typed(node.left)
            y,b = self.typed(node.right)
            w = max(8,a,b)
            require(0<a<=16 and 0<b<=16,"expected scalar arithmetic")
            if isinstance(node.op,(ast.Div,ast.Mod)):
                self.guard(y>0)
            op = {ast.Add:lambda:x+y,ast.Mult:lambda:x*y,ast.Sub:lambda:x-y,
                  ast.Div:lambda:x/y,ast.Mod:lambda:x%y}[type(node.op)]
            value = z.simplify(op())
            self.guard(fits(value,w))
            return value,w
        raise ValueError(ast.dump(node))

    def before_word(self,at,w=8):
        return self.before["market",at,w]

    def after_word(self,at):
        return self.after["market",at,8]


def required(p):
    m = p.before_word
    value = p.ix[1,8]
    return z.And(p.signed,p.ix[0,1]==4,p.meta["market"]["lamports"]>0,
                 m(0,4)==int.from_bytes(b"MKTP","little"),m(4,1)==0,
                 m(48,32)==p.meta["authority"]["key"],p.clock>m(288),value>0,value<=PRICE_LIMIT)


def universal(text):
    p = Price(text)
    domain = z.And(*p.domain)
    prove("Price admission prefix for all words",domain,p.prefix==required(p))
    unchanged = [after==p.before[key] for key,after in p.after.items() if key not in WRITES]
    event = [x==y for x,y in zip(p.event,(4,p.clock,p.ix[1,8],0,0),strict=True)]
    prove("Price frame, mark, last slot and event for all words",domain,
          z.And(*unchanged,*event,p.after_word(280)==p.ix[1,8],p.after_word(288)==p.clock))


def family(text,mode):
    """All families leave both input indices, roles and account metadata free.

    First price: every possible instruction value. One-slot: every possible
    value at a half-sized budget. Constant premium: all positive elapsed
    times through 2**32 with a funding rate of one index unit per slot.
    The two discounted cases allow every old 64-bit remainder, including
    values above the new basis, using an explicit seven-term premium sum.
    """
    empty = mode=="first"
    fixed = {240:100,272:100<<32,280:0 if empty else MARK,288:100,296:CENTER,
             320:0 if empty else 1,328:0 if empty else 1,336:0 if empty else 1,
             344:0 if empty else 1,424:0,432:0,440:100,448:CENTER}
    slot = 101
    price = None
    allowed = []
    residual = 0
    if mode in ("first","half-step"):
        price = z.Int("new_price")
        gain = (price-fixed[280])*10000
        if not empty:
            allowed.append(z.And(MARK-36000<=price,price<=MARK+36000))
    elif mode in ("accrue+","accrue-"):
        sign = 1 if mode.endswith("+") else -1
        elapsed = z.Int("elapsed")
        slot,price = elapsed+100,MARK
        fixed[296] += sign*10**6
        gain = -sign*z.If(elapsed<=WINDOW,elapsed,WINDOW)
    else:
        require(mode in ("decay+","decay-"),"unknown case")
        sign = 1 if mode.endswith("+") else -1
        slot,price = 107,MARK+sign*71999
        fixed[272] += 100<<48
        fixed[296] += sign*2_000_000_000
        fixed[448] += sign*2_000_000_000_000
        fixed.update({320:5,328:5,336:13,344:17})
        del fixed[424],fixed[432]
        # The specification sums decaying premiums, independently of the
        # implementation's progression product. Budget leaves 10,000 units.
        pending = 2_000_000_000_000+sum(max(0,2_000_000_000-i*100_000_000) for i in range(7))
        funding = min(pending*MARK//UNIT,(MARK*100//10000-abs(price-MARK))*10000)
        charged = (funding*UNIT+MARK-1)//MARK
        residual = sign*min(pending-charged,10_000_000_000*WINDOW)
        gain = (price-MARK)*10000-sign*funding
    p = Price(text,fixed,price,slot)
    domain = list(p.domain)
    if mode.startswith("accrue"):
        domain.extend([elapsed>=1,elapsed<=2**32])
    effect = [p.after_word(448)==CENTER+residual]
    for delta,k,rem,oi,raw in [(gain,304,424,320,336),(-gain,312,432,328,344)]:
        units = max(1,fixed[raw])
        contracts = fixed[oi] if fixed[raw] else 1
        old = p.before_word(rem)
        credit = z.If(old<units,old,units-1)
        total = units*p.before_word(k)+credit+contracts*delta
        new_index = total/units
        allowed.append(fits(new_index,8))
        effect.extend([p.after_word(k)==new_index,p.after_word(rem)==total%units])
    return z.And(*domain),p.ok,z.And(required(p),*allowed),z.And(*effect)


def verify(text,mode):
    domain,ok,allowed,effect = family(text,mode)
    prove("Price "+mode+" acceptance",domain,ok==allowed)
    prove("Price "+mode+" exact indices, remainders and funding",z.And(domain,allowed),effect)


def reversal(text):
    """Compose actual generated source twice. Neither leg has funding.

    The move is one price unit either way and neither side divides evenly.
    All initial indices and residues are arbitrary words. The second call
    consumes the first call's outputs, including indices and remainders.
    """
    state = {240:100,272:0,280:MARK,288:100,296:CENTER,320:5,328:5,
             336:13,344:17,440:100,448:CENTER}
    up = Price(text,state,MARK+1,101)
    carry = {**state,**{at:up.after_word(at) for _,at,_ in WRITES}}
    down = Price(text,carry,MARK,102)
    premise = z.And(*up.domain,*down.domain,up.ok,down.ok)
    claim = [down.after_word(280)==MARK,down.after_word(448)==CENTER]
    for k,r,raw in ((304,424,13),(312,432,17)):
        rem = up.before_word(r)
        claim.extend([down.after_word(k)==up.before_word(k),
                      down.after_word(r)==z.If(rem<raw,rem,raw-1)])
    prove("Price DownAndUpCancel for two cut sides, no funding",premise,z.And(*claim))


def funding_sum():
    """Audit.Funding's progression sum on arbitrary integer parameters.

    Before exhaustion all terms are nonnegative and the tail after the
    first zero is zero. Establish the induction step without enumerating
    the 720,000 slots. This is an arithmetic lemma, separate from the
    source checks for constant premium and seven-slot decay.
    """
    q,s,n = z.Reals("premium speed n")
    def twice(k):
        return k*(2*q-s*(k-1))
    domain = z.And(q>=0,s>=0,n>=0,n<WINDOW)
    prove("Arithmetic progression base and positive-term step",
          z.And(domain,q>=n*s),
          z.And(twice(0)==0,twice(n+1)==twice(n)+2*(q-n*s)),"QF_NRA")
    prove("A faded premium cannot grow back",
          z.And(domain,q<=n*s),q<=(n+1)*s,"QF_NRA")


def control(text,mode,pattern,replacement):
    changed,count = re.subn(pattern,replacement,text)
    require(count>0 and changed!=text,"missing mutation "+pattern)
    domain,ok,allowed,effect = family(changed,mode)
    solver = z.SolverFor("QF_LIA")
    solver.set(timeout=10000)
    solver.add(domain,z.Or(ok!=allowed,z.And(allowed,z.Not(effect))))
    require(solver.check()==z.sat,"undetected mutation "+pattern)
    print("MUTATION REJECTED",mode,pattern)


def main(project):
    compiler = Path(os.environ.get("ROOTBIT_HOME", HERE.parents[1]/"rootbit")).resolve()
    sys.path.insert(0,str(compiler))
    from rb import ir
    require(compiler in Path(ir.__file__).resolve().parents,"unexpected compiler")
    row = json.loads((project/"inventory.json").read_text())["selectors"]["4"]
    path = (project/row["output"]).resolve()
    require(row["generated"] and path.parent==project.resolve(),"missing generated price source")
    raw = path.read_bytes()
    require(sha256(raw).hexdigest()==row["source_sha256"],"inventory mismatch")
    source = raw.decode("utf8")
    require(ir.encode_typed(source)[0],"missing checked IR")
    print("Price source",row["source_sha256"],flush=True)
    funding_sum()
    universal(source)
    for name in ("first","half-step","accrue+","accrue-","decay+","decay-"):
        verify(source,name)
    reversal(source)
    control(source,"first",r"market\.updater == authority\.key","market.updater != authority.key")
    control(source,"half-step",r"(?m)^market\.long_k = .+$","market.long_k = 0")
    control(source,"accrue+",r"\b720000\b","720001")
    control(source,"decay-",r"\b7200000000000\b","14400000000000")
    control(source,"decay+",r"(?m)^market\.rem_short = .+$","market.rem_short = 0")


if __name__=="__main__":
    main(Path(sys.argv[1]))
