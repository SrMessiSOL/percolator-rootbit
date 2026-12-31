"""ClaimCall source obligations for Core 521fd3c and abe5eed, indexed by byte offset.

Assume two distinct, writable, correctly owned accounts in order, a 472-byte
market, a portfolio with at least its 136-byte prefix, two input bytes, a
successful clock read, sufficient compute and the documented primitive
semantics. Model the full portfolio size check, keys, all three distribution
authorities, slot selection, checked arithmetic and effects explicitly.
This does not certify the ABI loader, error ordering, compilation, the linked
ELF, rollback, or arbitrary histories. No signers or economic invariants are
assumed. Conservation is of five ledger balances, not external token custody.
"""
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

import z3 as z

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from source_market import CheckedSource, ID, MAX, fits, prove, require

M,P="resolution","portfolio"
WIDTH={"u64":8,"u128":16}


class Claim(CheckedSource):
    """Symbolically execute this finite subset of checked Rootbit.

    Reuse record packing and scalar reads, never the port generator's IR.
    The selected Leg is an arbitrary 96-byte row. No alias assumptions are
    needed between its fields: they are disjoint slices. Only affine offsets
    into this single row are accepted. Each read and store gets a separate
    safety obligation under the guards that precede it.
    """
    def __init__(self,source):
        from rb import ir
        require(ir.encode_typed(source)[0],"missing typed source")
        lines=[s for line in source.splitlines() if (s:=line.split("#",1)[0].strip())]
        require(re.fullmatch("program "+ID,lines[0]) and lines[1]=="checked integers" and
                lines[2]=="input tag:u8 slot:u8","unexpected claim input")
        self.env,self.ix,self.refs,self.regions={},{},{},{}
        self.meta,self.before,self.mutable={},{},{}
        self.roles,self.domain,self.constraints=[],[],[]
        self.stores,self.clear,self.safe=[],[],[]
        self.clock=self.symbol("clock",8)
        self.length=self.symbol("portfolio_size",8)
        self.record("",lines[2].split()[1:])
        for line in lines[3:5]:
            decl,role,*fields=line.split()
            require(decl=="account" and role not in self.meta,"unexpected account")
            flags=[]
            while fields and ":" not in fields[0]:
                flags.append(fields.pop(0))
            self.meta[role]={k:self.symbol(role+"."+k,w) for k,w in (("key",32),("lamports",8))}
            self.roles.append((role,tuple(flags),self.record(role,fields)))
        require(self.roles==[(M,("mut","owned"),472),(P,("mut","owned","prefix"),136)],"account ABI")
        self.domain.extend([self.meta[M]["key"]!=self.meta[P]["key"],self.length>=136])
        self.after=self.before.copy()
        self.leg={(at,w):self.symbol("leg_"+str(at),w)
                  for at,w in ((0,1),(1,1),(2,2),(4,4),(8,8),(16,32),
                               (48,8),(56,8),(64,8),(72,8),(80,8),(88,8))}
        self.path=z.BoolVal(True)
        stack=[]
        i=5
        while i<len(lines)-2:
            line=lines[i]
            if line.startswith("if "):
                cond=self.expr(line[3:])
                require(z.is_bool(cond),line)
                stack.append((self.path,cond,set(self.env),False))
                self.path=z.And(self.path,cond)
            elif line in ("else","end"):
                require(stack,"unmatched branch")
                parent,cond,scope,had_else=stack.pop()
                for key in self.env.keys()-scope:
                    self.mutable.pop(key,None)
                    del self.env[key]
                self.path=parent
                if line=="else":
                    require(not had_else,"duplicate else")
                    stack.append((parent,cond,scope,True))
                    self.path=z.And(parent,z.Not(cond))
            elif m:=re.fullmatch(r"require (.+) else (\d+)",line):
                self.guard(self.expr(m[1]))
            elif m:=re.fullmatch(fr"(let|var) ({ID}):(u64|u128) = (.+)",line):
                require(m[2] not in self.env,"shadowed binding")
                val=self.expr(m[4])
                self.guard(fits(val,WIDTH[m[3]]))
                self.env[m[2]]=val
                if m[1]=="var":
                    self.mutable[m[2]]=WIDTH[m[3]]
            elif m:=re.fullmatch(fr"({ID}(?:\.{ID})?) = (.+)",line):
                key=m[1]
                val=self.expr(m[2])
                if "." in key:
                    loc=self.refs[key]
                    self.guard(fits(val,loc[2]))
                    self.stores.append((self.path,loc))
                    self.after[loc]=z.If(self.path,val,self.after[loc])
                else:
                    require(key in self.mutable,"immutable assignment")
                    self.guard(fits(val,self.mutable[key]))
                    self.env[key]=z.If(self.path,val,self.env[key])
            elif m:=re.fullmatch(fr"for ({ID}) in 0\.\.(\d+)",line):
                require(not stack and m[1] not in self.env and not self.clear and 0<int(m[2])<=128,
                        "unsupported loop")
                call=re.fullmatch(r"store64\(tail\(portfolio\), (.+), (.+)\)",lines[i+1])
                require(call and lines[i+2]=="done" and i+3==len(lines)-2,"unexpected loop body")
                for j in range(int(m[2])):
                    self.env[m[1]]=z.IntVal(j)
                    at=self.relative(self.expr(call[1])+136,8)
                    value=self.expr(call[2])
                    self.guard(fits(value,8))
                    self.clear.append((at,value))
                del self.env[m[1]]
                i+=2
            else:
                raise ValueError("unsupported claim statement "+line)
            i+=1
        log=re.fullmatch(r"log64\((.*)\)",lines[-2])
        require(log and not stack and lines[-1]=="accept","expected single final event")
        self.event=tuple(self.expr(x.strip()) for x in log[1].split(","))
        require(len(self.event)==5,"wrong event arity")
        for value in self.event:
            self.guard(fits(value,8))
        self.ok=z.And(*self.constraints)

    def relative(self,address,width):
        at=z.simplify(address-(136+96*self.ix[1,1]))
        require(z.is_int_value(at),"not a constant offset into the selected record")
        at=at.as_long()
        require(0<=at<=96-width,"outside selected record")
        valid=z.And(self.ix[1,1]<8,address>=136,address+width<=self.length)
        self.safe.append(z.Implies(z.And(self.path,*self.constraints),valid))
        self.guard(valid)
        return at

    def read(self,node):
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and not node.keywords:
            name,args=node.func.id,node.args
            if name=="is_zero":
                require(len(args)==3 and isinstance(args[0],ast.Name) and args[0].id==M and
                        all(isinstance(v,ast.Constant) and type(v.value) is int for v in args[1:]),
                        "unsupported zero probe")
                at,length=args[1].value,args[2].value
                require(length==32 and any(r==M and off<=at and at+length<=off+w
                                          for r,off,w in self.regions.values()),"key bounds")
                return z.If(z.And(*(self.after[M,at+n,8]==0 for n in range(0,length,8))),1,0)
            if name in ("load8","load64","key_matches","data_len"):
                require(isinstance(args[0],ast.Name) and args[0].id==P,"unexpected source")
                if name=="data_len":
                    require(len(args)==1,"data_len")
                    return self.length
                require(not self.clear and len(args)==(3 if name=="key_matches" else 2),"late or invalid read")
                width={"load8":1,"load64":8,"key_matches":32}[name]
                at=self.relative(self.read(args[1]),width)
                val=self.leg[at,width]
                if name=="key_matches":
                    require(isinstance(args[2],ast.Name),"key origin")
                    return z.If(val==self.meta[args[2].id]["key"],1,0)
                return val
            if name=="u128":
                require(len(args)==1,"cast")
                val=self.read(args[0])
                self.guard(fits(val,16))
                return val
            require(name in ("clock_slot","u64"),"unsupported primitive")
        if isinstance(node,ast.BinOp) and isinstance(node.op,(ast.Mult,ast.Div)):
            def wide(n):
                return (isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=="u128")
            if isinstance(node.op,ast.Div):
                require(isinstance(node.left,ast.BinOp) and isinstance(node.left.op,ast.Mult)
                        and wide(node.left.left) and wide(node.left.right) and wide(node.right),"ratio shape")
                top,den=self.read(node.left),self.read(node.right)
                self.guard(den>0)
                value=top/den
                self.guard(fits(value,16))
                return value
            if wide(node.left) or wide(node.right):
                require(wide(node.left) and wide(node.right),"mixed product")
                value=self.read(node.left)*self.read(node.right)
                self.guard(fits(value,16))
                return value
        return super().read(node)


def promises(p):
    """Independent account-offset rendering of Audit/Resolve.lean ClaimCall."""
    def market(at):
        return p.before[M,at,8]
    def present(at):
        return z.Sum([market(at+i) for i in (0,8,16,24)])>0

    pool,insurance,gains,buffer,rewards=map(market,(360,368,376,392,400))
    capital=p.before[P,104,8]
    gain=p.leg[64,8]
    numerator,denominator=market(408),market(416)
    product=gain*numerator
    ratio=product/denominator
    pay=z.If(denominator==0,0,ratio)
    last=gain==gains
    insured=present(112)
    loose=z.If(present(144),0,buffer)
    to_insurance=z.If(present(80),0,loose)
    remaining=pool-pay
    new_insurance=z.If(insured,insurance+remaining+to_insurance,0)
    new_rewards=rewards+z.If(insured,loose-to_insurance,remaining+loose+insurance)
    room=z.And(fits(new_insurance,8),fits(new_rewards,8))
    allowed=z.And(p.ix[0,1]==17,p.ix[1,1]<8,p.length==904,p.meta[M]["lamports"]>0,
                  p.meta[P]["lamports"]>0,p.before[M,0,4]==int.from_bytes(b"MKTP","little"),
                  p.before[P,0,4]==int.from_bytes(b"PFLO","little"),p.before[M,4,1]==2,
                  p.before[P,8,32]==p.before[M,16,32],p.leg[0,1]!=0,p.leg[1,1]==0,
                  p.leg[16,32]==p.meta[M]["key"],p.leg[48,8]==0,p.leg[88,8]==0,
                  pay<=pool,gain<=gains,fits(capital+pay,8),z.Implies(last,room))
    expected={(P,104,8):capital+pay,(M,376,8):gains-gain,(M,360,8):z.If(last,0,remaining),
              (M,368,8):z.If(last,new_insurance,insurance),(M,392,8):z.If(last,buffer-loose,buffer),
              (M,400,8):z.If(last,new_rewards,rewards)}
    state=z.And(*(actual==expected.get(loc,p.before[loc]) for loc,actual in p.after.items()))
    frame=z.And(*(z.Not(path) for path,loc in p.stores if loc not in expected),
                [at for at,_ in p.clear]==list(range(0,96,8)),*(value==0 for _,value in p.clear))
    balances=[(P,104,8),*((M,k,8) for k in (360,368,392,400))]
    conserved=z.Sum([p.before[k] for k in balances])==z.Sum([p.after[k] for k in balances])
    event=z.And(*(a==b for a,b in zip(p.event,(17,p.clock,gain,0,0),strict=True)))
    return allowed,dict(Effect=state,Frame=frame,Conservation=conserved,Event=event),product,ratio


def bounds():
    # A stronger real inequality establishes room for every UInt64 product.
    x,y=z.Reals("gain numerator")
    prove("Claim widened product fits",z.And(0<=x,x<=MAX,0<=y,y<=MAX),
          z.And(0<=x*y,x*y<=MAX**2,x*y<2**128),"QF_NRA")
    # Euclidean division of nonnegative integers has r in [0,d).
    # The real bound -1 < q implies 0 <= q when q is an integer.
    n,d,q,r=z.Reals("n d q r")
    prove("Claim floor quotient bound",z.And(0<=n,n<=MAX**2,1<=d,d<=MAX,
          n==q*d+r,0<=r,r<d),z.And(q> -1,q<=n),"QF_NRA")
    # Check a selected slot cannot overlap the header or a different slot.
    i,j=z.Ints("selected other")
    a,b=136+96*i,136+96*j
    prove("Claim rows disjoint",z.And(i>=0,i<8,j>=0,j<8,i!=j),
          z.And(a>=136,a+96<=904,z.Or(a+96<=b,b+96<=a)))


def linear(goal):
    """Never silently discharge a different product or divisor."""
    stack=[goal]
    seen=set()
    while stack:
        term=stack.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        require(term.decl().kind() not in (z.Z3_OP_IDIV,z.Z3_OP_DIV,z.Z3_OP_MOD),term)
        if z.is_mul(term):
            require(sum(not z.is_int_value(x) for x in term.children())<=1,term)
        stack.extend(term.children())
    return goal


def verify(source):
    bounds()
    p=Claim(source)
    allowed,effects,product,ratio=promises(p)
    # Replace the *same exact* numerator product and positive-denominator
    # quotient on both sides. Proving all bounded integers, independently,
    # is stronger than proving just the reachable pairs. No abstract SAT
    # result is used as a witness for a legal claim.
    wide,divided=z.Ints("wide_product floor_ratio")
    domain=z.And(*p.domain,wide>=0,wide<=MAX**2,divided>=0,divided<=MAX**2)
    goals={"ReadAndStoreBounds":z.And(*p.safe),
           "OnlyIf":z.Implies(p.ok,allowed),"Works":z.Implies(allowed,p.ok)}
    goals.update({label:z.Implies(p.ok,claim) for label,claim in effects.items()})
    for label,claim in goals.items():
        relaxed=z.substitute(claim,(ratio,divided),(product,wide))
        prove("Claim source "+label,domain,linear(z.simplify(relaxed)))
    return list(goals)


def witness(source,label,gain=5,numer=2,denom=3,change=None,terminal=True):
    if change is not None:
        old,new=change
        require(source.count(old)==1,old)
        source=source.replace(old,new)
    p=Claim(source)
    allowed,effects,_,_=promises(p)
    if label=="OnlyIf":
        mismatch=z.And(p.ok,z.Not(allowed))
    elif label=="Works":
        mismatch=z.And(allowed,z.Not(p.ok))
    elif change is not None:
        mismatch=z.And(allowed,p.ok,z.Not(effects[label]))
    else:
        mismatch=z.And(allowed,p.ok,*effects.values())
    # Use the exact arithmetic and a concrete position on the last row.
    # For terminal redistribution also demand the final outstanding gain.
    fixed=[(p.leg[64,8],z.IntVal(gain)),(p.before[M,408,8],z.IntVal(numer)),
           (p.before[M,416,8],z.IntVal(denom)),(p.ix[1,1],z.IntVal(7))]
    test=z.And(*p.domain,mismatch,p.before[M,376,8]==gain+int(not terminal))
    concrete=z.simplify(z.substitute(test,*fixed))
    solver=z.SolverFor("QF_LIA")
    solver.set(timeout=10000)
    solver.add(concrete)
    require(solver.check()==z.sat,("missing concrete witness",label,change))
    print("WITNESS" if change is None else "MUTATION REJECTED",label,change or "")


def main(report=None):
    require(__debug__,"assertions required")
    compiler=Path(os.environ.get("ROOTBIT_HOME",HERE.parents[1]/"rootbit")).resolve()
    sys.path.insert(0,str(compiler))
    import rb
    require(compiler in Path(rb.__file__).resolve().parents,"unexpected compiler")
    raw=(HERE/"claim_resolved.root").read_bytes()
    if report is not None and (report/"project/build.json").is_file():
        project=report/"project"
        build=json.loads((project/"build.json").read_text())
        if build.get("reference") is not None:
            from project_candidate import CANDIDATE
            require(build["reference"]==CANDIDATE and build["complete"] and not build["manual"],
                    "unreviewed claim build")
            require(raw.count(b" reserved:u32 ")==1,"unexpected portfolio header")
            raw=raw.replace(b" reserved:u32 ",b" bankrupt:u32 ")
            require(sha256(raw).hexdigest()==build["bindings"]["17"]["source"],"wrong claim binding")
    digest=sha256(raw).hexdigest()
    if report is not None:
        project=report/"project"
        row=json.loads((project/"inventory.json").read_text())["selectors"]["17"]
        require(row["generated"] and row["source_sha256"]==digest and
                (project/row["output"]).read_bytes()==raw,"claim differs from CLI output")
    print("Claim source sha256",digest,flush=True)
    source=raw.decode("utf8")
    claims=verify(source)
    witness(source,"positive unsigned claim, rounded down")
    witness(source,"partial payout with outstanding gains",terminal=False)
    witness(source,"zero denominator",denom=0)
    witness(source,"maximal product and exact maximum payout",gain=MAX,numer=MAX,denom=MAX)
    controls=[
        ("OnlyIf","load64(portfolio, base + 88) == 0","load64(portfolio, base + 88) == 1"),
        ("Works","slot < 8","slot < 7"),
        ("Effect","resolution.denominator > 0","resolution.denominator > 3"),
        ("Effect","is_zero(resolution, 112, 32)","is_zero(resolution, 144, 32)"),
        ("Effect","load64(portfolio, base + 64)","load64(portfolio, base + 48)"),
        ("Conservation","resolution.pool - pay","resolution.pool - 1"),
        ("Frame","for j in 0..12","for j in 0..11"),
        ("Frame","offset + j * 8, 0)","offset + j * 8, 1)"),
        ("Event","clock_slot(), gain,","clock_slot(), pay,")]
    for label,old,new in controls:
        witness(source,label,change=(old,new))
    if report is not None:
        result=dict(selector=17,source_sha256=digest,scope=__doc__,source_obligations=claims,
                    concrete_witnesses=4,mutations_rejected=len(controls),full_elf_semantics_certified=False)
        (report/"claim-source.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
