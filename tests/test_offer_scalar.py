"""Independent concrete checks on emitted callback fragments, not whole handlers."""
import ast
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tools"))
from port_offer_scalar import lower


def execute(pair,values):
    """Run the generated scalar fragment with checked unsigned intermediates."""
    lines,result = pair
    env = dict(values)
    def read(node):
        if isinstance(node,ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node,ast.Name):
            return env[node.id]
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name):
            bits = {"u64":64,"u128":128}[node.func.id]
            value = read(node.args[0])
            assert 0<=value<2**bits
            return value
        if isinstance(node,ast.Compare):
            a,b = read(node.left),read(node.comparators[0])
            return {ast.Lt:a<b,ast.LtE:a<=b,ast.Eq:a==b,ast.NotEq:a!=b,
                    ast.Gt:a>b,ast.GtE:a>=b}[type(node.ops[0])]
        assert isinstance(node,ast.BinOp),node
        a,b = read(node.left),read(node.right)
        return {ast.Add:lambda:a+b,ast.Sub:lambda:a-b,ast.Mult:lambda:a*b,ast.Div:lambda:a//b,
                ast.Mod:lambda:a%b,ast.BitOr:lambda:a|b,ast.BitAnd:lambda:a&b,
                ast.BitXor:lambda:a^b}[type(node.op)]()
    def expr(s):
        return read(ast.parse(s,mode="eval").body)
    active = [True]
    def flat(program):
        block=None
        for line in program:
            s=line.strip()
            if s.startswith("for "):
                assert block is None and re.fullmatch(r"for \w+ in 0\.\.63",s)
                block=[]
            elif s=="done":
                assert block is not None and len(block)==4
                for _ in range(63):
                    yield from block
                block=None
            elif block is not None:
                block.append(line)
            else:
                yield line
        assert block is None
    for line in flat(lines):
        s = line.strip()
        if s.startswith("if "):
            active.append(active[-1] and expr(s[3:]))
        elif s=="else":
            active[-1] = active[-2] and not active[-1]
        elif s=="end":
            active.pop()
        elif active[-1]:
            if s.startswith("require "):
                test,code = s[8:].split(" else ")
                if not expr(test):
                    return ("error",int(code))
            else:
                m = re.fullmatch(r"(?:(?:let|var) )?(\w+)(?::u(64|128))? = (.+)",s)
                assert m,s
                value = expr(m[3])
                assert 0<=value<2**int(m[2] or "64"),s
                env[m[1]] = value
    assert active==[True]
    def output(x):
        if isinstance(x,dict):
            return {k:output(v) for k,v in x.items()}
        if isinstance(x,list):
            return list(map(output,x))
        return None if x is None else expr(x)
    return output(result)


def main(ref):
    core = ref/"Percolator/Core/Impl"
    constants = (ref/"Percolator/Layout.lean").read_text()
    names = ["Trade","TradeWithMatcher","TakeoverProgram","TradeRecords","TradeFill","Portfolio","Settle"]
    modules = [(core/(n+".lean")).read_text() for n in names]
    modules.append((ref/"Percolator/MatcherRequest.lean").read_text())
    def emit(n,args):
        return lower(modules,constants,n,args)
    def fields(prefix,names):
        return {k:prefix+k for k in names.split()}
    market = fields("m","id cash insurance owed lent mark imBps mmBps minMargin word0 lastSlot maxStale")
    market.update({k:fields(k,"k contracts units") for k in ("long","short")})
    p,q = [fields(k,"long short entryK unpaid mm im lock") for k in ("p","q")]
    args = ["capA","capB","qty","slot","flags","first","second",market,p,q]
    trade,matcher,take = [emit(n+".lookCalc",args) for n in names[:3]]
    values = dict(capA=0,capB=0,qty=0,slot=20,flags=1,first=2,second=3)
    for record in (market,market["long"],market["short"],p,q):
        values.update({v:0 for v in record.values() if isinstance(v,str)})
    values.update(mid=44,mmark=1_000_000,mimBps=500,mminMargin=2,mmmBps=300,
                  mlastSlot=18,mmaxStale=5,mcash=10,mowed=100,punpaid=40,qunpaid=60)
    # An unpaid 40/60 split counts as 4/6 initial margin credit. The 10
    # in the pool cannot pay either gain without taking from the other.
    for handler in (trade,matcher):
        assert execute(handler,values)==[1,6,9]
        assert execute(handler,dict(values,qty=1,slot=25))==[1+(3<<32),2,3]
        assert execute(handler,dict(values,pmm=1))==("error",32)
        assert execute(handler,dict(values,first=2**64-1))==("error",34)
    assert execute(trade,dict(values,qmm=1,qty=1))==[1,2,3]
    assert execute(matcher,dict(values,qmm=1,qty=1))==("error",32)
    # The takeover has the same arity, with gains, other and flags in
    # the fifth through seventh inputs, and in that order in its result.
    assert execute(take,values)==[61,6,65539]
    assert execute(take,dict(values,mcash=100))==("error",32)
    assert execute(take,dict(values,slot=25,plong=100,pim=5,pmm=3,
                             longunits=100,longcontracts=100))==[1,6,65539+(1<<32)]
    accept = emit("TradeWithMatcher.accept","buys reduce most limit price size had".split())
    order = dict(buys=1,reduce=0,most=100,limit=50,price=49,size=60,had=10)
    assert execute(accept,order) is None
    for name,value,reason in (("buys",0,35),("reduce",1,35),("size",0,32),("price",10**12+1,32)):
        assert execute(accept,{**order,name:value})==("error",reason)
    position = emit("TradeRecords.positionOf","word units entry unpaid mm im lock".split())
    for side in (0,1,2,3):
        got = execute(position,dict(word=0x1320001+(side<<8),units=57,entry=4,unpaid=6,mm=9,im=10,lock=8))
        assert got==dict(long=57 if side==1 else 0,short=57 if side==2 else 0,
                         entryK=4,unpaid=6,mm=9,im=10,lock=8)
    offer = emit("TradeWithMatcher.offerCalc",["buys","qty","limit","slot",market,q])
    quoted = dict(values,qty=33,buys=1,limit=4,qshort=12,shortunits=18,shortcontracts=15)
    got = execute(offer,quoted)
    assert got==dict(flags=1+(2<<16),marketId=44,qty=33,mark=1_000_000,bandBps=200,makerContracts=10),got
    assert execute(offer,dict(quoted,limit=0))==("error",50)
    # Distinct nested destructuring and a helper with no application names.
    sample = """namespace Arithmetic
structure Output where
  (x y : UInt64)
@[inline] def pair (a b : UInt64) : Scalar (UInt64 × (UInt64 × UInt64)) := do
  return (a, (b, ← checkedAdd a b))
def run (a b : UInt64) : Scalar Output := do
  let (x, (y, z)) ← pair a b
  let result : Output := { x := x ^^^ y, y := z }
  return result
end Arithmetic"""
    alt = lower([sample],constants,"Arithmetic.run",["a","b"])
    for op,expected in [("^^^",lambda x,y:x^y),("|||",lambda x,y:x|y),("&&&",lambda x,y:x&y)]:
        snippet=lower([sample.replace("^^^",op)],constants,"Arithmetic.run",["a","b"])
        for a,b in [(0,0),(2**63,1),(2**63-1,2**63),(2**62+1,2**62+3)]:
            assert execute(snippet,dict(a=a,b=b))==dict(x=expected(a,b),y=a+b)
    assert execute(alt,dict(a=10,b=6))==dict(x=12,y=16)
    assert execute(alt,dict(a=2**64-1,b=6))==("error",34)
    # Mutations in the imported dependency and price guards must matter.
    changed = [s.replace("excess slot last ≤ maxAge","excess slot last < maxAge") for s in modules]
    changed_trade = lower(changed,constants,"Trade.lookCalc",args)
    edge = dict(values,qty=7,slot=23)
    assert execute(changed_trade,edge)!=execute(trade,edge)
    for old,new in [("p.lock ≤ p.mm","p.bad ≤ p.mm"),("Settle.marginFor t","missing t"),
                    ("p.entryK == side.k","p.entryK == side.invalid")]:
        modified = [s.replace(old,new) for s in modules]
        assert modified!=modules
        try:
            lower(modified,constants,"Trade.lookCalc",args)
        except (KeyError,ValueError):
            continue
        raise AssertionError("unsupported source accepted "+old)
    print("Three look callbacks, position conversion, offer and accept fragments checked. Full operations unresolved.")


if __name__=="__main__":
    main(Path(sys.argv[1]))
