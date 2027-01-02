"""ClearPosition, Audit 521fd3c. Symbolic interpretation of the generated source.

The loader supplies two distinct writable owned accounts, exact instruction
length, valid market size and a readable clock. We check the declared ABI,
the portfolio length guard, admission and every data effect on success.
For ItWorks we assume precisely the local consequences of Sane and VaultCovers
listed in contract(). Connecting these assumptions to all portfolios and the
vault, global Sane preservation, error precedence and ELF/runtime semantics
remain separate obligations. Witnesses are local calls, not complete chains.
"""
import ast
from hashlib import sha256
from pathlib import Path
import re
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from source_market import CheckedSource, ID, MAX, fits, prove, require

HEADER, STRIDE, CAPACITY = 136, 96, 8
SIZE = HEADER + STRIDE * CAPACITY


def clean(src):
    return [s for line in src.splitlines() if (s:=line.split("#",1)[0].strip())]


def split(src):
    lines = clean(src)
    begin = next(i for i,s in enumerate(lines) if s.startswith("var "))
    stop = next(i for i,s in enumerate(lines) if s.startswith("let "))
    return lines[:begin],lines[begin:stop],lines[stop:]


def scan(fragment):
    """Unroll the actual forward search, retaining arbitrary duplicate ids."""
    grammar = (
        r"var (?P<off>\w+):u64 = (?P<none>\d+) for (?P<j>\w+) in 0\.\.(?P<n>\d+) "
        r"if load8\(portfolio, (?P<active>\d+) \+ (?P=j) \* (?P<stride>\d+)\) != 0 "
        r"if load64\(portfolio, (?P<id>\d+) \+ (?P=j) \* (?P=stride)\) == market\.mid "
        r"(?P=off) = (?P=j) \* (?P<step>\d+) break end end done require (?P=off) < (?P<limit>\d+) else \d+")
    m = re.fullmatch(grammar," ".join(fragment))
    require(m and m["off"]=="offset" and m["j"]!=m["off"],"unsupported indexed search")
    n,active,mid,stride,step,none,limit = (int(m[x]) for x in ("n","active","id","stride","step","none","limit"))
    require(n<=CAPACITY and (active,mid,stride)==(HEADER,HEADER+8,STRIDE)
            and max(n*step,none,limit)<=MAX,"invalid search layout or arithmetic")
    flags = z.IntVector("active",CAPACITY)
    ids = z.IntVector("id",CAPACITY)
    needle = z.Int("needle")
    domain = z.And(fits(needle,8),*(fits(v,1) for v in flags),*(fits(v,8) for v in ids))
    matches = [z.And(f!=0,x==needle) for f,x in zip(flags,ids)]
    offset,live = z.IntVal(none),z.BoolVal(True)
    for j in range(n):
        take = z.And(live,flags[j]!=0,ids[j]==needle)
        offset = z.If(take,j*step,offset)
        live = z.And(live,z.Not(take))
    # Independent list specification. A later match must never override
    # an earlier one, even if the earlier position fails a later key check.
    first = [z.And(hit,*(z.Not(e) for e in matches[:i])) for i,hit in enumerate(matches)]
    any_hit = z.Or(*matches)
    accepted = offset<limit
    claim = z.And(accepted==any_hit,
                  *(z.Implies(hit,offset==i*STRIDE) for i,hit in enumerate(first)))
    unique = z.Sum([z.If(t,1,0) for t in matches])==1
    chosen = z.And(*(z.Implies(t,z.And(accepted,offset==i*STRIDE)) for i,t in enumerate(matches)))
    return domain,claim,unique,chosen,matches,flags,ids,needle


class Indexed(CheckedSource):
    """Interpret the body once for an arbitrary successfully matched slot.

    A relative load or store must resolve to a constant byte displacement
    within that slot. All addresses are derived from parsed expressions.
    32-byte key equality uses four complete little-endian words.
    """
    def __init__(self,src):
        head,_,body = split(src)
        self.length = z.Int("portfolio_length")
        super().__init__("\n".join(head+["log64(0, 0, 0, 0, 0)","accept"]))
        require(self.roles==[("market",("mut","owned"),472),("portfolio",("mut","owned","prefix"),HEADER)]
                and self.size==1 and self.refs["market.mid"]==("market",8,8)
                and self.refs["market.status"]==("market",4,1),"changed ABI")
        require(not self.written and set(self.env)=={"tag"},"unexpected effects before search")
        self.head_ok = self.ok
        self.domain.append(fits(self.length,8))
        self.i = z.Int("position")
        self.domain.append(z.And(0<=self.i,self.i<CAPACITY))
        self.offset = self.i*STRIDE
        self.env["offset"] = self.offset
        self.active = self.symbol("active_byte",1)
        self.side = self.symbol("side_byte",1)
        self.flags = self.symbol("reserved_bits",6)
        self.row = {0:self.active+256*self.side+65536*self.flags}
        for at in range(8,STRIDE,8):
            self.row[at] = self.symbol("position_"+str(at),8)
        self.original = self.row.copy()
        self.division = None
        self.quotient = self.symbol("floor_quotient",8)
        self.mutable = {"offset"}
        self.interpret(body)
        self.ok = z.And(*self.constraints)

    def read(self,node):
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and not node.keywords:
            name,args = node.func.id,node.args
            if name=="data_len":
                require(len(args)==1 and isinstance(args[0],ast.Name) and args[0].id=="portfolio","prefix length")
                return self.length
            if name in ("load8","load64","key_matches"):
                require(len(args)==(3 if name=="key_matches" else 2) and
                        isinstance(args[0],ast.Name) and args[0].id=="portfolio","record read")
                pos = z.simplify(self.read(args[1])-self.offset-HEADER)
                require(z.is_int_value(pos),"unresolved relative address")
                at = pos.as_long()
                if name=="load8":
                    require(at==1 and self.row[0] is self.original[0],"expected side byte")
                    return self.side
                if name=="load64":
                    require(at in self.row,"read outside selected row")
                    return self.row[at]
                require(isinstance(args[2],ast.Name) and args[2].id=="market" and at==16,"key comparison")
                key = sum(self.row[at+8*j]*2**(64*j) for j in range(4))
                return z.If(key==self.meta["market"]["key"],1,0)
            if name=="u64" and len(args)==1:
                # Bind the exact wide multiply/divide AST, then abstract just
                # its quotient. The separate real-arithmetic lemma below
                # proves the bounds used in the linear obligations.
                div = args[0]
                require(isinstance(div,ast.BinOp) and isinstance(div.op,ast.Div)
                        and isinstance(div.left,ast.BinOp) and isinstance(div.left.op,ast.Mult)
                        and self.division is None,"unsupported wide conversion")
                def wide(x):
                    require(isinstance(x,ast.Call) and isinstance(x.func,ast.Name)
                            and x.func.id=="u128" and len(x.args)==1 and not x.keywords,"expected u128")
                    return self.read(x.args[0])
                a,b,c = map(wide,(div.left.left,div.left.right,div.right))
                self.division = self.path,a,b,c
                self.guard(c>0)
                return self.quotient
        return super().read(node)

    def write_word(self,address,value):
        relative = z.simplify(self.expr(address)-self.offset)
        require(z.is_int_value(relative) and relative.as_long() in self.row,"store outside row")
        at = relative.as_long()
        raw = self.expr(value)
        self.guard(fits(raw,8))
        self.row[at] = z.If(self.path,raw,self.row[at])

    def interpret(self,lines):
        frames = []
        i = 0
        while i<len(lines)-2:
            s = lines[i]
            if s.startswith("if "):
                cond = self.expr(s[3:])
                require(z.is_bool(cond),"expected comparison")
                frames.append((self.path,cond,False,set(self.env)))
                self.path = z.And(self.path,cond)
            elif s in ("else","end"):
                require(frames,"unmatched branch")
                outer,cond,other,seen = frames.pop()
                for k in self.env.keys()-seen:
                    del self.env[k]
                    self.mutable.discard(k)
                self.path = outer
                if s=="else":
                    require(not other,"duplicate else")
                    frames.append((outer,cond,True,seen))
                    self.path = z.And(outer,z.Not(cond))
            elif m:=re.fullmatch(r"require (.+) else \d+",s):
                self.guard(self.expr(m[1]))
            elif m:=re.fullmatch(fr"(let|var) ({ID}):u64 = (.+)",s):
                require(m[2] not in self.env,"shadowed binding")
                value = self.expr(m[3])
                self.guard(fits(value,8))
                self.env[m[2]] = value
                if m[1]=="var":
                    self.mutable.add(m[2])
            elif m:=re.fullmatch(fr"({ID}(?:\.{ID})?) = (.+)",s):
                dest = m[1]
                value = self.expr(m[2])
                if "." in dest:
                    where = self.refs[dest]
                    self.guard(fits(value,where[2]))
                    self.after[where] = z.If(self.path,value,self.after[where])
                    self.written.add(where)
                else:
                    require(dest in self.mutable,"assignment to fixed local")
                    self.guard(fits(value,8))
                    self.env[dest] = z.If(self.path,value,self.env[dest])
            elif m:=re.fullmatch(fr"for ({ID}) in 0\.\.(\d+)",s):
                store = re.fullmatch(r"store64\(tail\(portfolio\), (.+), (.+)\)",lines[i+1])
                require(store and lines[i+2]=="done" and m[1] not in self.env and 0<int(m[2])<=128,"row loop")
                for j in range(int(m[2])):
                    self.env[m[1]] = z.IntVal(j)
                    self.write_word(store[1],store[2])
                del self.env[m[1]]
                i += 2
            elif m:=re.fullmatch(r"store64\(tail\(portfolio\), (.+), (.+)\)",s):
                self.write_word(m[1],m[2])
            else:
                raise ValueError("unknown statement "+s)
            i += 1
        log = re.fullmatch(r"log64\((.+)\)",lines[-2])
        require(not frames and log and lines[-1]=="accept","invalid terminal effect")
        self.event = [self.expr(t.strip()) for t in log[1].split(",")]
        require(len(self.event)==5 and self.division is not None,"unsupported result")
        for v in self.event:
            self.guard(fits(v,8))


def floor_bounds():
    # For positive d, the mathematical floor q satisfies q*d<=u*c<(q+1)*d.
    # Prove bounds by excluding their integral negations on the reals.
    u,c,d,q = z.Reals("units contracts basis quotient")
    cut = z.And(0<=u,u<=MAX,0<=c,c<=MAX,c<d,d<=MAX,q>=0,q*d<=u*c,u*c<(q+1)*d)
    prove("wide product, nonzero divisor and representable quotient",cut,
          z.And(d>0,u*c<=MAX**2,q<=u),"QF_NRA")
    prove("cut removes at most its contracts and leaves covered units",z.And(cut,u<=d),
          z.And(q<=c,q+1>c+u-d),"QF_NRA")


def contract(p):
    f = p.before
    m = lambda at: f["market",at,8]
    h = lambda at: f["portfolio",at,8]
    status = f["market",4,1]
    row = p.original
    side,units,gain,mm,im,locked = p.side,row[48],row[64],row[72],row[80],row[88]
    long = side==1
    index = z.If(long,m(304),m(312))
    oi = z.If(long,m(320),m(328))
    raw = z.If(long,m(336),m(344))
    q = p.quotient
    held = z.If(raw<=oi,units,q)
    domain = z.And(*p.domain,p.active!=0,row[8]==m(8),p.meta["portfolio"]["key"]!=p.meta["market"]["key"],
                   z.Implies(raw>oi,z.And(q<=units,z.Implies(units<=raw,z.And(q<=oi,q>=oi+units-raw)))))
    branch,x,y,d = p.division
    operands = z.And(branch==(raw>oi),z.Implies(branch,z.And(x==units,y==oi,d==raw)))
    header = z.And(p.ix[0,1]==13,p.meta["market"]["lamports"]!=0,p.meta["portfolio"]["lamports"]!=0,
                   p.length==SIZE,f["market",0,4]==int.from_bytes(b"MKTP","little"),
                   f["portfolio",0,4]==int.from_bytes(b"PFLO","little"),z.Or(status==0,status==1))
    key = sum(row[at]*2**(8*(at-16)) for at in (16,24,32,40))
    allowed_position = z.And(key==p.meta["market"]["key"],side!=0,row[56]==index,
                             z.Or(status==1,z.And(status==0,held==0)))
    constraints = z.And(oi>=held,raw>=units,m(352)>=1,h(104)+locked<=MAX,
                        h(112)>=locked,h(120)>=mm,h(128)>=im)
    allowed = z.And(header,allowed_position,constraints)
    # Local projections, not a second independent assumption that the
    # arithmetic checks succeed. Each total is the selected row plus the
    # contribution of all other rows, and the vault covers all liabilities.
    other = z.IntVector("remaining_sums",3)
    sane = z.And(f["market",16,32]==f["portfolio",8,32],z.Or(side==1,side==2),units>0,units<=raw,
                 oi<=raw,m(352)>0,h(104)+h(112)<=MAX,*(x>=0 for x in other),
                 *(h(at)==v+x for at,v,x in zip((112,120,128),(locked,mm,im),other)))
    works = z.And(header,allowed_position,sane)
    changed = {("market",at,8) for at in (320,328,336,344,352)}
    changed.update(("portfolio",at,8) for at in (104,112,120,128))
    require(p.written<=changed,"an unrelated field may be modified")
    gone = z.If(status==1,held,0)
    nxt = lambda at:p.after["market",at,8]
    market = z.And(nxt(352)+1==m(352),nxt(320)+z.If(long,gone,0)==m(320),
                   nxt(328)+z.If(long,0,gone)==m(328),nxt(336)+z.If(long,units,0)==m(336),
                   nxt(344)+z.If(long,0,units)==m(344))
    preserved = z.If(long,nxt(320)<=nxt(336),nxt(328)<=nxt(344))
    flat = dict(row)
    flat.update({0:p.active+65536*p.flags,48:0,72:0,80:0,88:0})
    legs = z.And(*(value==z.If(gain==0,0,flat[at]) for at,value in p.row.items()))
    money = z.And(p.after["portfolio",104,8]==h(104)+locked,
                  *(p.after["portfolio",at,8]+v==h(at) for at,v in ((112,locked),(120,mm),(128,im))))
    event = z.And(*(a==b for a,b in zip(p.event,(13,p.clock,units,0,0),strict=True)))
    return dict(domain=domain,operands=operands,header=header,allowed=allowed,works=works,
                position=allowed_position,market=market,money=money,legs=legs,event=event,
                preserved=preserved,oi=oi,raw=raw,index=index,status=status)


def witness(source,status,gain,side,change=None):
    if change:
        old,new = change
        require(source.count(old)==1,"ambiguous mutation "+old)
        source = source.replace(old,new)
    p = Indexed(source)
    t = contract(p)
    r = p.original
    # Exact floor(3*20/100)=0 in the active example. For winding down,
    # floor(3*60/100)=1. Thus the examples exercise the nontrivial path.
    contracts = 20 if status==0 else 60
    concrete = z.And(p.i==7,t["status"]==status,p.side==side,r[48]==3,t["raw"]==100,t["oi"]==contracts,
                     p.quotient==3*contracts//100,r[64]==gain,r[88]==20,r[72]==25,r[80]==30,
                     p.active==1,p.flags==90210,p.before["market",8,8]==10,p.before["market",352,8]==1,
                     p.before["portfolio",112,8]==20,p.before["portfolio",120,8]==25,p.before["portfolio",128,8]==30)
    obs = z.And(p.ok,t["position"],t["market"],t["money"],t["legs"],t["event"])
    s = z.SolverFor("QF_LIA")
    s.set(timeout=10000)
    dom,correct,unique,selected,_,flags,ids,needle = scan(split(source)[1])
    s.add(dom,correct,unique,selected,needle==p.before["market",8,8],
          flags[-1]==p.active,ids[-1]==r[8],*(v==0 for v in flags[:-1]))
    s.add(t["domain"],concrete,t["works"],z.Not(obs) if change else obs)
    require(s.check()==z.sat,"missing local witness "+str(change))
    print("MUTATION REJECTED" if change else "LOCAL WITNESS",change or (status,gain,side))


def main(source):
    print("ClearPosition source SHA256",sha256(source.encode()).hexdigest())
    _,fragment,_ = split(source)
    domain,correct,unique,chosen,*_ = scan(fragment)
    prove("first active record, including duplicate identifiers and no match",domain,correct)
    prove("unique identified position reaches its exact slot",z.And(domain,unique),chosen)
    i,j,disp = z.Ints("matched other byte")
    base = HEADER+i*STRIDE
    prove("all stores are disjoint from the header and every other slot",
          z.And(0<=i,i<CAPACITY,0<=j,j<CAPACITY,i!=j,0<=disp,disp<STRIDE),
          z.And(HEADER<=base+disp,base+disp<SIZE,z.Or(base+disp<HEADER+j*STRIDE,base+disp>=HEADER+(j+1)*STRIDE)))
    truncated = [s.replace("0..8","0..7") for s in fragment]
    dom,bad,_,_,hits,*_ = scan(truncated)
    s = z.SolverFor("QF_LIA")
    s.add(dom,z.Not(bad),hits[-1],*(z.Not(hit) for hit in hits[:-1]))
    require(s.check()==z.sat,"missing truncated search counterexample")
    print("MUTATION REJECTED truncated final slot")
    floor_bounds()
    p = Indexed(source)
    t = contract(p)
    dom = t["domain"]
    prove("wide division bound to actual source operands",dom,t["operands"])
    prove("OnlyIf record and status checks",dom,p.head_ok==t["header"])
    prove("OnlyDeadOrWindingDown and exact checked acceptance",dom,p.ok==t["allowed"])
    prove("ItWorks under local Sane and vault projections",z.And(dom,t["works"]),z.And(p.ok,t["preserved"]))
    for name,keys in [("MyMoneyIsFree",("money","legs")),("OthersKeepTheirs",("market",)),("Event",("event",))]:
        prove(name,z.And(dom,p.ok),z.And(*(t[k] for k in keys)))
    witness(source,0,0,1)
    witness(source,1,23,2)
    witness(source,1,0,1)
    witness(source,1,23,2,("offset + 72, 0","offset + 64, 0"))
    witness(source,1,0,1,("0..12","0..11"))
    witness(source,1,23,2,("market.short_oi = contracts - held","market.short_oi = contracts"))
    witness(source,1,23,2,("portfolio.capital + locked","portfolio.capital + mm"))
    witness(source,1,23,2,("clock_slot(), units","clock_slot(), gain"))


if __name__=="__main__":
    main((Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"clear_position.root").read_text())
