"""WithdrawCollateral source obligations on CLI output, including the ALL rule.

Assume fixed declared ABI, distinct first seven roles, correct ownership
and writable checks, available clock, local setup, and lookup's contract:
fetch the requested key from a duplicate-free prefix of trailing accounts
with the stated size and owner or refuse. Model a missing lookup explicitly.
Check the signed transfer operands before assuming a valid PDA and a funded
classic SPL TransferChecked. No proof of the lookup primitive, compiler,
ELF, runtime, external programs or reachability of a whole chain.
"""
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from source_market import CheckedSource, MAX, fits, prove, require
from source_payout import SPL, witness
from backing_invariants import products

# Raw SHA-256 of Program.lean, Records.lean and Impl/WithdrawCollateral.lean.
# The reviewed upstream input decides which promise applies. A missing store
# in the new source must never select the old one-write contract.
HISTORICAL=(
    "b27cec669c49165ab18f5371b78bae64753b31fa217b5c525a345e886c1a1ef6",
    "30658afe7273ae9eb30bec5214f082806525a484ac978af38597110849145292",
    "0431722aa86fd03ee3f6fe1d2bf399b9845849a59856ace8dfb8ae7415a74c99",
)
CURRENT=(
    "8c346ef5c8161bbd013de423b0f1489df9586628df06319cba3f816b4a8f2457",
    "77d93f36746a8e2457a16db09a035b71d9441496a7a8654736e01a1514d083b1",
    "441d4e7b3897e87b540ee788ca48facba3badd2e71c2baf66d4e54c6015f2833",
)
FLAG=("portfolio",4,4)


def reviewed_source(project,compiler):
    inventory=json.loads((project/"inventory.json").read_text())
    rows=inventory["selectors"]
    row=rows["7"]
    require(row["generated"] is True and row["output"]=="lookup.root" and not row["linked_only"]
            and row["entry"]=="Withdraw.withdrawEntry" and row["operation"]=="IxOp.withdrawCollateral",
            "generated lookup")
    inputs=inventory["dispatcher_sha256"],inventory["records_sha256"],row["handler_sha256"]
    require(inputs in (HISTORICAL,CURRENT),"unreviewed lookup inputs")
    current=inputs==CURRENT
    tags={0,2,*range(4,18),19,*range(21,28 if current else 27)}
    require(set(rows)==set(map(str,tags)),"unexpected dispatcher")
    path=(project/row["output"]).resolve()
    require(path.parent==project,"lookup path outside project")
    raw=path.read_bytes()
    require(sha256(raw).hexdigest()==row["source_sha256"],"lookup digest")
    if current:
        from build_port import BASE,CANDIDATE,CURRENT_COMPILER
        meta=json.loads((project/"build.json").read_text())
        compiler_id=subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()
        require(meta["reference"]==CANDIDATE and meta["profile_base"]==BASE
                and compiler_id==meta["compiler"]==CURRENT_COMPILER
                and inventory["complete"] is True and inventory["missing"]==[]
                and meta["complete"] is True and meta["manual"]==[] and meta["generated"]==sorted(tags)
                and meta["bindings"]["7"]["source"]==row["source_sha256"]
                and sha256((project/"program.elf").read_bytes()).hexdigest()==meta["elf_sha256"],
                "unbound candidate withdrawal")
    print("WithdrawCollateral", "abe5eed" if current else "521fd3c",row["source_sha256"],flush=True)
    return raw.decode("utf8"),current


class WithdrawalSource(CheckedSource):
    """Interpret the single conditional assignment lowered by fixed()."""
    def read(self,node):
        if isinstance(node,ast.IfExp):
            return z.If(self.read(node.test),self.read(node.body),self.read(node.orelse))
        return super().read(node)


def fixed(lines,current,withdraw_all=False):
    """Delete the read-only scan only after isolating its entire body."""
    start = lines.index("for i in 0..8")
    stop = lines.index("done")
    require(lines[9:11] == [f'callee spl "{SPL}"',"account markets remaining lookup 248"]
            and lines[start-1] == "let now:u64 = clock_slot()" and stop > start, "scan ABI")
    tail = lines[stop+1:-3]
    if withdraw_all:
        # Read both arms from the generated program. Their values are u64
        # inputs or fields, so taking either arm adds no arithmetic effects.
        require(current and lines[2]=="input tag:u8 amount:u64" and
                not any(s.startswith("portfolio.") for s in lines[11:start]),
                "withdrawal ALL ABI")
        operand = r"(amount|portfolio\.capital)"
        old = re.fullmatch(r"var resolved:u64 = "+operand, tail[0])
        cond = re.fullmatch(r"if (amount == [0-9]+)", tail[1])
        new = re.fullmatch("resolved = "+operand, tail[2])
        require(old and cond and new and tail[3]=="end", "withdrawal ALL branch")
        tail = [f"let resolved:u64 = {new[1]} if {cond[1]} else {old[1]}", *tail[4:]]
    body = lines[:9]+lines[11:start]+tail+lines[-2:]
    require(all(s.startswith(("require ","let ","portfolio.")) for s in body[9:-2]), "unexpected effect")
    p = (WithdrawalSource if withdraw_all else CheckedSource)("\n".join(body))
    require(p.roles == [("dex",("owned",),80),("portfolio",("mut","owned"),904),
                        ("owner",("signer",),0),("destination",("mut",),0),("mint",(),0),("vault",("mut",),0)]
            and p.size == 9 and p.regions["portfolio.positions"] == ("portfolio",136,768), "layout")
    header="portfolio.bankrupt" if current else "portfolio.reserved"
    require(p.refs.get(header)==FLAG and p.refs.get("portfolio.magic")==("portfolio",0,4)
            and p.refs.get("portfolio.capital")==("portfolio",104,8),"withdrawal header ABI")
    call = re.fullmatch(
        r'invoke\(spl,\[(.+),sign_with\((\w+), \["(\w+)", (\w+\.key), explicit_bump\((\w+\.\w+)\)\]\)\],'
        r'\[u8\((.+)\),u64\((.+)\),u8\((.+)\)\]\)', lines[-3])
    require(call, "one signed CPI")
    seed,bump,code,qty,dec = (p.expr(call[n]) for n in range(4,9))
    p.signed = z.Bool("owner_signed")
    p.ok = z.And(p.signed,*p.constraints,fits(code,1),fits(qty,8),fits(dec,1))
    p.domain.append(z.Distinct(*(m["key"] for m in p.meta.values())))
    k = ("portfolio",104,8)
    word,cap,locked,initial = p.ix[1,8],p.before[k],p.before["portfolio",112,8],p.before["portfolio",128,8]
    amount = z.If(word==MAX,cap,word) if withdraw_all else word
    p.amount = amount
    stays = cap - amount + locked
    p.basic = z.And(p.ix[0,1]==7,p.signed,
        *(p.meta[r]["lamports"]>0 for r in ("dex","portfolio","destination","vault")),
        p.before["dex",0,4]==int.from_bytes(b"PDEX","little"),
        p.before["portfolio",0,4]==int.from_bytes(b"PFLO","little"),
        p.before["portfolio",8,32]==p.meta["dex"]["key"],
        p.before["portfolio",40,32]==p.meta["owner"]["key"],
        p.before["dex",8,32]==p.meta["mint"]["key"],p.before["dex",40,32]==p.meta["vault"]["key"],
        word > 0,amount <= cap,stays <= MAX)
    p.allowed = z.And(p.basic,initial <= stays)
    p.initial = initial
    writes={k,FLAG} if current else {k}
    p.effects = {
        "capital":z.And(p.after[k]==cap-amount, p.after[k]+locked>=initial),
        "frame":z.And(p.written==writes,*(v==p.before[loc] for loc,v in p.after.items() if loc not in writes)),
        "PaysOut":z.And(call.groups()[:3]==("write(vault),read(mint),write(destination)","vault","dvlt"),
                        seed==p.meta["dex"]["key"],bump==p.before["dex",4,1],code==12,qty==amount,
                        dec==p.before["dex",5,1]),
        "event":z.And(*(a==b for a,b in zip(p.event,(7,amount,0,0,0),strict=True)))}
    if current:
        p.effects["clean header"]=z.And(FLAG in p.written,p.after[FLAG]==0,
                                        p.after["portfolio",0,4]==int.from_bytes(b"PFLO","little"))
    p.qty = qty
    return p, lines[start+1:stop]


class Leg(CheckedSource):
    """One arbitrary iteration. No loop-carried state or store is admitted."""
    def __init__(self, lines, clock):
        require(lines[0]=="let base:u64 = 136 + i * 96"
                and lines[3]=="lookup found = markets[load_key(portfolio, base + 16)] size 472 else 122"
                and lines[-3:]==["endlookup","end","end"], "lookup shape")
        self.domain,self.constraints,self.ops = [],[],[]
        self.env = {"now":clock}
        self.domain.append(fits(clock,8))
        self.meta = {"found":{"lamports":self.symbol("rent",8)}}
        self.row = {n:self.symbol(f"leg{n}",1 if n<2 else 8) for n in (0,1,48,56,72,80,88)}
        self.m = {n:self.symbol(f"market{n}",4 if n==0 else 1 if n==4 else 8)
                  for n in (0,4,208,216,256,264,280,288,304,312,320,328,336,344)}
        self.passed = z.Bool("lookup_succeeded")
        self.cut,self.value,self.mm,self.im = z.Ints("cut_units open_value mm_share im_share")
        self.path = z.BoolVal(True)
        require(all(s.startswith("if ") for s in lines[1:3]),"open flags")
        self.look = z.And(*(self.expr(s[3:]) for s in lines[1:3]))
        self.path = self.look
        self.guard(self.passed)
        stack,mutable = [],set()
        for line in lines[4:-3]:
            if line.startswith("if "):
                cond = self.expr(line[3:])
                stack.append((self.path,cond))
                self.path = z.And(self.path,cond)
            elif line=="else":
                outer,cond = stack.pop()
                require(cond is not None,line)
                self.path = z.And(outer,z.Not(cond))
                stack.append((outer,None))
            elif line=="end":
                self.path,_ = stack.pop()
            elif m:=re.fullmatch(r"require (.+) else \d+",line):
                self.guard(self.expr(m[1]))
            elif m:=re.fullmatch(r"(let|var) (reg\d+):(u64|u128) = (.+)",line):
                require(m[2] not in self.env,line)
                if m[3]=="u128":
                    require(m[1]=="let",line)
                    val=self.ceil(m[4])
                else:
                    val=self.expr(m[4])
                    self.guard(fits(val,8))
                    if m[1]=="var":
                        mutable.add(m[2])
                self.env[m[2]]=val
            elif m:=re.fullmatch(r"(reg\d+) = (.+)",line):
                require(m[1] in mutable,line)
                val=self.expr(m[2])
                self.guard(fits(val,8))
                self.env[m[1]]=z.If(self.path,val,self.env[m[1]])
            else:
                raise ValueError(line)
        require(not stack and len(self.ops)==5,"scan not closed")
        self.ok=z.And(*self.constraints)
        self.spec(clock)

    def read(self,node):
        if isinstance(node,ast.Call):
            name=node.func.id
            if name.startswith("load"):
                role,off=node.args
                if role.id=="portfolio":
                    require(isinstance(off,ast.BinOp) and isinstance(off.op,ast.Add) and off.left.id=="base","row")
                    n=off.right.value
                    require(name==("load8" if n<2 else "load64"),"width")
                    return self.row[n]
                require(role.id=="found" and name==("load32" if off.value==0 else "load8" if off.value==4 else "load64"),"market")
                return self.m[off.value]
            require(name=="u64",name)
        if isinstance(node,ast.BinOp):
            require(isinstance(node.op,(ast.Add,ast.Sub,ast.Div)),"scalar op")
        return super().read(node)

    def ceil(self,text):
        # Match the complete checked ceiling identity, not only its divisor.
        # Abstract each result by a fresh integer. Both value computations
        # have identical operands, proved independently below.
        a,b,d = re.fullmatch(r"\(u128\((reg\d+)\) \* u128\((reg\d+)\) \+ (.+)",text).groups()
        n=len(self.ops)
        if n==0:
            den=re.fullmatch(r"u128\((reg\d+) - 1\)\) / u128\(\1\)",d)[1]
            divisor=self.env[den]
        else:
            divisor=1_000_000 if n in (1,3) else 10_000
            require(d==f"{divisor-1}) / {divisor}",text)
        self.ops.append((z.And(self.path,*self.constraints),self.env[a],self.env[b],divisor))
        self.guard(divisor>0 if n==0 else z.BoolVal(True))
        return (self.cut,self.value,self.mm,self.value,self.im)[n]

    def spec(self,clock):
        l,m=self.row,self.m
        self.active=z.And(l[0]!=0,l[1]!=0)
        index,oi,basis=(z.If(l[1]==1,m[i],m[i+8]) for i in (304,320,336))
        raw=l[48]
        units=z.If(basis==0,0,z.If(basis<=oi,raw,self.cut))
        self.domain += [0<=self.cut,self.cut<=raw,0<=self.value,self.value<=MAX**2,
                        z.Implies(units==0,self.value==0)]
        for share in (self.mm,self.im):
            self.domain += [share>=0,z.Implies(self.value<=MAX,share<=MAX**2),
                            z.Implies(self.value==0,share==0)]
        self.inputs=[(raw,oi,basis),(units,m[280],1_000_000),(self.value,m[216],10_000),
                     (units,m[280],1_000_000),(self.value,m[208],10_000)]
        cushion=z.If(basis<=oi,0,-((-units)/2_000_000))
        def margin(part):
            return z.If(raw==0,0,z.If(part+cushion>=m[256],part+cushion,m[256]))
        self.required_mm=margin(self.mm)
        self.required_im=margin(self.im)
        self.allowed=z.Implies(self.active,z.And(self.passed,self.meta["found"]["lamports"]>0,
            m[0]==int.from_bytes(b"MKTP","little"),l[56]==index,
            z.Or(m[4]!=0,z.And(m[280]>0,clock<=m[288]+m[264])),self.value<=MAX,
            l[72]==self.required_mm,l[80]==self.required_im,l[88]>=l[72]))


def parse(source,current,withdraw_all=False):
    from rb import ir
    require(ir.encode_typed(source)[0],"typed source")
    lines=[s for raw in source.splitlines() if (s:=raw.split("#",1)[0].strip())]
    p,body=fixed(lines,current,withdraw_all)
    return p, Leg(body,p.clock)


def sample(r):
    # Concrete exact products: one uncut unit worth 1, both rates 100%.
    l,m=r.row,r.m
    return z.And(l[0]==1,l[1]==1,l[48]==1,m[320]==1,m[336]==1,
                 m[280]==1_000_000,m[208]==10_000,m[216]==10_000,m[256]==1,
                 r.value==1,r.mm==1,r.im==1)


def verify(source,current,withdraw_all=False):
    products()
    a,b,d=z.Reals("raw oi basis")
    prove("cut quotient fits",z.And(0<=a,a<=MAX,0<=b,b<d,1<=d,d<=MAX),
          z.And(a*b<=a*d,0<=a*b+d-1,a*b+d-1<(a+1)*d,a*b+d-1<2**128),"QF_NRA")
    p,r=parse(source,current,withdraw_all)
    domain=z.And(*p.domain)
    row=z.And(*r.domain)
    prove("Withdraw Basic and initial coverage",domain,p.ok==p.allowed)
    prove("Withdraw WorksWithoutPositions",z.And(domain,p.basic,p.initial==0),p.ok)
    for label,claim in p.effects.items():
        prove("Withdraw "+label,z.And(domain,p.ok),claim)
    vault,dest=z.Ints("vault_balance dest_balance")
    funded=z.And(fits(vault,8),fits(dest,8),vault>=p.qty,dest+p.qty<=MAX)
    prove("Withdraw funded SPL",z.And(domain,p.ok,funded),
          z.And(fits(vault-p.qty,8),fits(dest+p.qty,8),p.qty==p.amount))
    prove("Withdraw open position iff lookup",row,r.look==r.active)
    for i,((reached,x,y,d),(u,v,w)) in enumerate(zip(r.ops,r.inputs,strict=True)):
        prove(f"Withdraw ceiling {i} operands",z.And(row,reached),
              z.And(x==u,y==v,d==w,fits(u,8),fits(v,8),w>0,
                    v<w if i==0 else True))
    prove("Withdraw one position OnlyIf",z.And(row,r.ok),r.allowed)
    prove("Withdraw one position Works",z.And(row,r.allowed),r.ok)
    # Eight disjoint exact copies of the row contract. Neither a break
    # nor data writes nor loop-carried temporaries are in the grammar.
    rows=z.BoolVector("scan",8)
    spec=z.BoolVector("positions",8)
    prove("Withdraw all eight positions",z.And(domain,*(a==b for a,b in zip(rows,spec))),
          z.And(p.ok,*rows)==z.And(p.allowed,*spec))
    signed=z.And(domain,p.ok,funded,z.Not(z.substitute(p.ok,(p.signed,z.BoolVal(False)))))
    witness("Withdraw no positions",signed,p.initial==0,row,r.ok,z.Not(r.active),z.Not(r.passed))
    witness("Withdraw one open position",signed,p.initial==1,row,r.ok,sample(r))
    if withdraw_all:
        key = ("portfolio",104,8)
        cap,locked = p.before[key],p.before["portfolio",112,8]
        all_free = p.ix[1,8]==MAX
        prove("Withdraw resolves amount word",domain,p.env["resolved"]==p.amount)
        prove("Withdraw ALL margin",z.And(domain,p.basic,all_free),p.ok==(p.initial<=locked))
        prove("Withdraw ALL pays free balance",z.And(domain,p.ok,all_free),
              z.And(p.after[key]==0,p.qty==cap,p.event[1]==cap))
        for balance in (0,37):
            witness(f"Withdraw ALL balance {balance}",signed,all_free,cap==balance,p.qty==balance,
                    p.initial==0,row,r.ok,z.Not(r.active),z.Not(r.passed))
        for old,new,label in [
            (f"if amount == {MAX}",f"if amount == {MAX-1}","different sentinel"),
            ("resolved = portfolio.capital","resolved = amount","raw transfer word"),
            ("u64(resolved)","u64(amount)","CPI uses word"),
            ("log64(tag, resolved,","log64(tag, amount,","event uses word")]:
            require(source.count(old)==1,old)
            q,_=parse(source.replace(old,new),current,withdraw_all)
            witness("Withdraw ALL MUTATION REJECTED "+label,*q.domain,q.allowed,
                    q.ix[1,8]==MAX,q.before[key]==0,
                    z.Not(z.And(q.ok,q.effects["PaysOut"],q.effects["event"])))
    if current:
        other=z.Int("other_bankrupt")
        prove("Withdraw admission independent of the old u32",z.And(domain,fits(other,4)),
              p.ok==z.substitute(p.ok,(p.before[FLAG],other)))
        for flag in (1,2**32-1):
            witness(f"Withdraw clears {flag:#x}",signed,p.initial==0,row,r.ok,z.Not(r.active),
                    p.before[FLAG]==flag,p.after[FLAG]==0)
        reset="portfolio.bankrupt = 0\n"
        require(source.count(reset)==1 and reset+"invoke(" in source,"reset before transfer")
        for replacement,label in [("", "omitted reset"),("portfolio.bankrupt = 1\n","wrong reset"),
                                  ("portfolio.magic = 0\n","wrong field")]:
            q,_=parse(source.replace(reset,replacement),current,withdraw_all)
            witness("Withdraw MUTATION REJECTED "+label,*q.domain,q.ok,q.before[FLAG]==1,
                    z.Not(q.effects["clean header"] if label!="wrong field" else q.effects["frame"]))
        admission="require amount > 0"
        q,_=parse(source.replace(admission,"require portfolio.bankrupt == 0 else 119\n"+admission),current,withdraw_all)
        witness("Withdraw MUTATION REJECTED old flag guard",*q.domain,q.allowed,
                q.before[FLAG]==1,z.Not(q.ok))
    paid = "resolved" if withdraw_all else "amount"
    for old,new,label in [
        ("require amount > 0","require amount >= 0","admission"),
        ("portfolio.capital = left","portfolio.capital = amount","capital"),
        ("portfolio.capital = left","portfolio.locked = left","frame"),
        ("explicit_bump(dex.vault_bump)","explicit_bump(dex.decimals)","PaysOut"),
        (f"u64({paid})","u64(1)","PaysOut"),
        (f"log64(tag, {paid},","log64(tag, 0,","event"),
        ("load64(found, 264)","load64(found, 256)","row"),
        ("load64(portfolio, base + 88)","load64(portfolio, base + 72)","row"),
        ("load8(portfolio, base + 0) != 0","load8(portfolio, base + 0) != 1","row")]:
        require(source.count(old)==1,old)
        q,s=parse(source.replace(old,new),current,withdraw_all)
        if label=="row":
            mismatch=z.And(*s.domain,sample(s),s.ok,z.Not(s.allowed))
        else:
            claim=q.allowed if label=="admission" else q.effects[label]
            mismatch=z.And(*q.domain,q.ok,z.Not(claim))
        witness("Withdraw MUTATION REJECTED "+old,mismatch)


if __name__=="__main__":
    compiler=Path(os.environ.get("ROOTBIT_HOME",HERE.parents[1]/"rootbit")).resolve()
    sys.path.insert(0,str(compiler))
    import rb
    require(compiler in Path(rb.__file__).resolve().parents,"compiler")
    project=Path(sys.argv[1]).resolve()
    verify(*reviewed_source(project,compiler))
