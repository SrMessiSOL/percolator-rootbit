"""Conditional source claims for the reviewed 24-operation portfolio walk.

The settlement prefix is assumed to return the audit's loss, leftover lock,
debt, margin, paid gain, unpaid balance and pools. We also assume successful
contract conversions (up and down), a representable position value and
correct source/loader semantics. We check the surrounding control and
interpret the actual generated scalar fragments at these boundaries.
This is not a proof of global Sane, full admission, Lean refinement or ELF.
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

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import source_walk as walk
from source_price import Price, fits
from backing_invariants import MAX, least, prove, require, words

LEAN="abe5eed176d2a18e48cf4c430c3c76d571fc74ee"
FILES={
    "Audit/Portfolio":"7c5a6be75c69b3ade1e332299036e92087a0633b71b5dc9e5a71aed316160c09",
    "Audit/Positions":"ad552946c65f61307796c94ff5bbaf4750654d0237f81326858ca49c42d197ad",
    "Impl/Portfolio":"109ced531565484978480c8636c669e404c643813236d07055a0a8c0ca69ad56",
    "Impl/PortfolioWalk":"4504249c04019834984b4173b273174c187fcc288168fd0c28c1672241b9178f",
}
PINS={
    10:("refresh.root","aa2e4a3ac0bba2591d5f07ac25f80de91c025a6e8fe6bc712e2048a8003a0b34"),
    12:("closeBroken.root","c6076f8a054216f57de0184648ef333facae6dbaf4d5da2fd0d940dc7bd16d4d"),
}


class Fragment(Price):
    """Use the checked integer expression semantics on a closed scalar block."""
    def __init__(self,lines,inputs):
        self.env={f"calc{k}" if isinstance(k,int) else k:v for k,v in inputs.items()}
        self.widths=dict.fromkeys(self.env,8)
        self.path=z.BoolVal(True)
        self.constraints=[]
        self.flags=[]
        self.stale=[]
        frames=[]
        for line in lines:
            if line.startswith("if "):
                test=self.expr(line[3:])
                frames.append((self.path,test,False))
                self.path=z.simplify(z.And(self.path,test))
            elif line in ("else","end"):
                self.path,test,other=frames.pop()
                if line=="else":
                    require(not other,"duplicate else")
                    frames.append((self.path,test,True))
                    self.path=z.simplify(z.And(self.path,z.Not(test)))
            elif m:=re.fullmatch(r"require (.+) else (34|106)",line):
                check=self.expr(m[1])
                if m[2]=="106":
                    self.stale.append(z.Implies(self.path,check))
                else:
                    self.guard(check)
            elif m:=re.fullmatch(r"(?:let|var) (\w+):u(64|128) = (.+)",line):
                key=m[1]
                require(key not in self.env,"duplicate local "+key)
                self.widths[key]=int(m[2])//8
                self.env[key]=self.expr(m[3])
                self.guard(fits(self.env[key],self.widths[key]))
            else:
                m=walk.match(r"(calc\d+) = (.+)",line)
                val=self.expr(m[2])
                self.guard(fits(val,self.widths[m[1]]))
                self.env[m[1]]=z.simplify(z.If(self.path,val,self.env[m[1]]))
        require(not frames,"missing end")
        self.ok=z.And(*self.constraints)

    def typed(self,node):
        # Only flag conjunctions use two bare variable operands in these
        # blocks. Prove the reduction to an ite separately before using it.
        if (isinstance(node,ast.BinOp) and isinstance(node.op,ast.Mult)
                and isinstance(node.left,ast.Name) and isinstance(node.right,ast.Name)):
            x,y=self.read(node.left),self.read(node.right)
            self.flags.append(z.Implies(self.path,z.Or(x==0,x==1)))
            return z.If(x==1,y,0),8
        return super().typed(node)

    def __getitem__(self,n):
        return self.env["calc"+str(n)]


def purse(lines):
    # The first and second visits read the same position and execute the
    # same settlement code up to the free/debt handoff.
    require([s.replace("look_","") for s in lines[47:627]]==lines[681:1261],"different settlement")
    left,mm,paid,due,free,debt=z.Ints("left mm paid due free debt")
    k=Fragment(lines[1100:1110],{85:left,109:mm})
    kept=least(left,mm)
    prove("12 lock after margin",words(left,mm),z.And(k.ok,k[128]==kept))
    look=Fragment([s.replace("look_","") for s in lines[621:655]],
                  {85:left,128:kept,156:paid,88:due,"free":free,"debt":debt})
    after=free+(left-kept)+paid
    bounds=words(left,mm,paid,due,free,debt)
    prove("12 first-pass free overflow and capped debt",bounds,
          z.And(look.ok==(after<=MAX),z.Implies(look.ok,z.And(
              look.env["next_a"]==after,look.env["next_b"]==least(debt+due,MAX)))))
    insurance,pool,lent=z.Ints("insurance pool lent")
    pay=Fragment(lines[1281:1367],{88:due,128:kept,109:mm,154:insurance,157:pool,158:lent,"free":free})
    amount=least(free,due)
    returned=least(amount,lent)
    domain=z.And(bounds,words(insurance,pool,lent))
    fits_pool=z.And(insurance+returned<=MAX,pool+amount-returned<=MAX)
    prove("12 debt paid in market order and zero top-up",domain,z.And(pay.ok==fits_pool,
          z.Implies(pay.ok,z.And(pay[174]==walk.excess(free,due),pay[175]==walk.excess(due,free),
                                pay[182]==kept,pay[170]==insurance+returned,pay[173]==lent-returned,
                                pay[172]==pool+amount-returned))))


def threshold(lines):
    fee,move=z.Ints("fee move")
    rate=Fragment(lines[702:712],{14:fee,15:move})
    prove("12 smaller fee or price step",words(fee,move),z.And(rate.ok,rate[17]==least(fee,move)))
    # Cut at the exact widened products. The two symbolic products are
    # independent, a stronger domain than the corresponding word products.
    value,charge=z.Ints("value_product charge_product")
    body=lines[1381:1398]
    for product,replacement,count in [
        ("u128(calc186) * u128(calc18)","u128(value_product)",2),
        ("u128(calc191) * u128(calc17)","u128(charge_product)",1)]:
        require(sum(s.count(product) for s in body)==count,"unexpected threshold product")
        body=[s.replace(product,replacement) for s in body]
    amounts=Fragment(body,{"value_product":value,"charge_product":charge})
    regular=z.And(0<=value,value<(MAX+1)*1000000,0<=charge,charge<(MAX+1)*10000)
    prove("12 leastOf staged floors for representable products",regular,z.And(
          amounts.ok,amounts[191]==value/1000000,amounts[193]==charge/10000))


def operation(lines):
    status,side,mark,now,last,age,limit,lock,unpaid,missing=z.Ints(
        "status side mark now last age threshold lock unpaid missing")
    params={1:side,7:status,11:last,12:age,18:mark,159:unpaid,175:missing,
            182:lock,193:limit,"walk_slot":now}
    valid=z.And(words(*params.values()),fits(status,1),fits(side,1))
    young=z.And(mark>0,now<=last+age)
    thin=z.And(side!=0,missing==0,unpaid==0,z.Or(lock==0,lock<limit),status==0,young)
    broke=missing>0
    attempt=z.Or(broke,thin)
    spent=Fragment(lines[1398:1466],params)
    prove("12 thin conjunction operands",valid,z.And(*spent.flags))
    prove("12 Thin and attempt to close",valid,z.And(spent.ok,(spent[212]==1)==thin,
          spent[215]==z.If(attempt,0,1)))
    mutant=Fragment([s.replace("calc182 < calc193","calc182 <= calc193") for s in lines[1398:1466]],params)
    walk.sat("12 MUTATION REJECTED strict lock equality",valid,lock==limit,limit>0,
             mutant.ok,mutant[212]==1,z.Not(thin))

    # The closed number of contracts (calc248) is a successful contracts
    # conversion. Everything from that word to the two branch joins is read
    # directly from the generated callback, including the fallback to paid.
    units,since,index,had,own,opposite,other,buffer,legs,mm,im,insurance,pool,lent,free,closed,n=z.Ints(
        "units since index had own opposite other buffer legs mm im insurance pool lent free closed count")
    args={2:units,13:since,25:index,28:had,31:own,37:opposite,39:other,40:buffer,41:legs,109:mm,126:im,
          170:insurance,172:pool,173:lent,174:free,248:closed,"spare":n}
    active=Fragment(lines[717:721],{7:status})
    prove("12 active flag",valid,z.And(active.ok,active[23]==z.If(status==0,1,0)))
    inputs={**params,**args,23:active[23],215:z.If(attempt,0,1)}
    code=lines[1466:1609]+lines[1623:1843]
    call=Fragment(code,inputs)
    require(len(call.stale)==1,"expected one oracle guard")
    sane=z.And(valid,words(*args.values()),n<8,had*1000<=MAX,
               z.Implies(broke,z.And(side!=0,lock==0,unpaid==0)),
               z.Implies(side==0,z.And(units==0,lock==0)))
    prove("12 close conjunction operands",sane,z.And(*call.flags))
    oracle=z.Or(status==1,z.And(status==0,young))
    prove("12 ClosedAtAYoungPrice guard",sane,call.stale[0]==z.Implies(broke,oracle))
    success=z.And(sane,call.ok,call.stale[0])
    remaining=had-closed
    cut=z.Or(z.And(remaining==0,own-units>0),
             z.And(remaining>0,z.Or(remaining*1000<own-units,remaining*1000<other)))
    stays=z.And(buffer+lock>0,z.Implies(had!=0,z.Not(cut)))
    forfeited=z.And(thin,stays)
    goes=z.Or(broke,forfeited)
    done=z.And(side==0,unpaid==0)
    from_buffer=least(missing,buffer)
    returned=least(from_buffer,lent)
    new_buffer=buffer+z.If(forfeited,lock,0)-from_buffer
    live=z.And(status==0,new_buffer!=0,z.Or(had==0,z.Not(cut)))
    prove("12 Goes, flat Done, no counter wrap and HealthyKeepsItsLock",success,z.And(
          call.env["next_a"]==free,call.env["next_c"]==n+z.If(goes,1,0),
          call[326]==z.If(z.Or(goes,done),1,0),call[325]==z.If(goes,0,lock),
          call[322]==z.If(goes,0,unpaid),call[321]==z.If(goes,0,index),
          call[323]==z.If(goes,0,mm),call[324]==z.If(goes,0,im)))
    prove("12 MarketMoney after payment including forfeited locks",success,z.And(
          call[316]==new_buffer,call[311]==pool+from_buffer-returned,
          call[312]==insurance+returned,call[313]==lent-returned))
    prove("12 OthersInTheMarket including slot and fallback",success,z.And(
          call[314]==z.If(goes,z.If(live,0,1),status),
          call[315]==z.If(z.And(goes,status==0,z.Not(live)),now,since),
          call[317]==legs-z.If(goes,1,0),call[318]==had-z.If(goes,closed,0),
          call[319]==own-z.If(goes,units,0),call[320]==opposite-z.If(z.And(goes,live),closed,0)))
    for name,case in [("broke wind-down",z.And(broke,status==1)),
                      ("forfeiture",z.And(forfeited,lock>0)),("thin fallback",z.And(thin,z.Not(stays))),
                      ("paid flat is not counted",done)]:
        walk.sat("12 WITNESS "+name,success,case)
    walk.sat("12 WITNESS stale rejection",sane,broke,status==0,now>last+age,z.Not(call.stale[0]))


def frame(lines):
    # The carry and physical write sites for the values proved above.
    expected="""market.pool = calc311
market.insurance = calc312
market.gains = calc155
market.lent = calc313
market.status = u8(calc314)
market.wind_down_slot = calc315
market.buffer = calc316
market.legs = calc317
if calc1 == 1
market.long_oi = calc318
market.long_raw = calc319
market.short_oi = calc320
else
market.short_oi = calc318
market.short_raw = calc319
market.long_oi = calc320
end
if calc326 == 1
for calc327 in 0..12
store64(tail(portfolio), offset + calc327 * 8, 0)
done
else""".splitlines()
    expected += [f"store64(tail(portfolio), offset + {56+i*8}, calc{321+i})" for i in range(5)]
    expected += ["end","free = next_a","spare = next_c","done"]
    require(lines[1843:1874]==expected,"close write or carry mismatch")
    count,initial=z.Ints("close_count old_marker")
    goes=z.Bool("goes")
    after=count+z.If(goes,1,0)
    mark=z.If(after!=0,1,initial)
    prove("12 HeaderStays induction over up to eight visits",z.And(0<=count,count<8,fits(initial,4)),
          z.And(0<=after,after<=8,(after!=0)==z.Or(count>0,goes),
                mark==z.If(z.Or(count>0,goes),1,initial)))


def conservation():
    # One term of BooksOnlyTheResults. Signed gain minus loss is the
    # original unpaid balance plus the result. The first and second pass
    # contributions telescope: free is exactly exhausted when free <= debt.
    locked,unpaid,result,paid,mm,available=z.Ints("locked_before unpaid_before result paid mm available")
    gain=walk.excess(unpaid+result,0)
    loss=walk.excess(0,unpaid+result)
    left=walk.excess(locked,loss)
    kept=least(left,mm)
    due=walk.excess(loss,locked)
    payment=least(available,due)
    missing=due-payment
    released=left-kept+paid
    spent=z.Bool("spent")
    domain=z.And(words(locked,unpaid,paid,mm,available),paid<=gain,
                 z.Implies(spent,z.And(missing==0,gain==paid)))
    removed=z.Or(spent,missing>0)
    final=z.If(removed,0,kept+gain-paid)
    forfeit=z.If(spent,kept,0)
    prove("12 BooksOnlyTheResults per-position identity including forfeit",domain,z.And(
        z.Implies(missing>0,z.And(gain==0,left==0)),
        final+forfeit+released-payment==locked+unpaid+result+missing))
    cap,releases,total=z.Ints("capital releases total_debt")
    free=cap+releases
    prove("12 free money is exhausted on entry to the final reduction",
          z.And(words(cap,releases,free),free<=total),free-least(free,total)==0)


def close(source):
    from rb import ir
    require(ir.encode_typed(source)[0],"untyped close")
    guards,tail=walk.parse(source,12,count_closes=True)
    require(guards==["require free <= debt else 116"],"unexpected admission")
    domain,ok,allowed,free,total=walk.decision(12,guards,count_closes=True)
    prove("12 admission iff free <= uncapped debt",domain,ok==allowed)
    walk.sat("12 WITNESS saturated tie admitted",domain,ok,free==MAX,total==MAX+1)
    _,strict,_,_,_=walk.decision(12,["require free < debt else 116"],count_closes=True)
    walk.sat("12 MUTATION REJECTED strict debt check",domain,ok,z.Not(strict),free==total)
    rows,valid,representable,same=walk.terminal(tail,count_closes=True)
    prove("12 terminal sums fit iff all additions succeed",rows,valid==representable)
    prove("12 zero capital and three exact stored sums",z.And(rows,valid),same)
    walk.sat("12 WITNESS overflowing terminal sum",rows,z.Not(valid))
    # One-based spans refer to the pinned generated source, never to the ELF.
    lines=[""]+[s.strip() for s in source.splitlines()]
    purse(lines)
    threshold(lines)
    operation(lines)
    frame(lines)
    conservation()


def main(lean,project,out):
    compiler=Path(os.environ["ROOTBIT_HOME"]).resolve()
    sys.path.insert(0,str(compiler))
    import rb
    require(compiler in Path(rb.__file__).resolve().parents,"compiler path")
    def head(path):
        return subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
    require(head(lean)==LEAN,"Lean revision")
    for name,pin in FILES.items():
        require(sha256((lean/"Percolator/Core"/(name+".lean")).read_bytes()).hexdigest()==pin,name)
    inventory=json.loads((project/"inventory.json").read_text())
    build=json.loads((project/"build.json").read_text())
    tags={0,2,*range(4,18),19,*range(21,28)}
    require(inventory["complete"] is True and not inventory["missing"]
            and inventory["selectors"].keys()==set(map(str,tags))
            and build["generated"]==sorted(tags) and build["manual"]==[] and build["complete"] is True
            and build["compiler"]==head(compiler),"expected complete reviewed 24-selector build")
    require(sha256((project/"program.elf").read_bytes()).hexdigest()==build["elf_sha256"],"build digest")
    walk.lookup()
    walk.accounting()
    for tag,(name,pin) in PINS.items():
        row=inventory["selectors"][str(tag)]
        data=(project/name).read_bytes()
        require(row["output"]==name and row["generated"] is True and row["handler_sha256"]==FILES["Impl/PortfolioWalk"]
                and sha256(data).hexdigest()==pin==row["source_sha256"]==build["bindings"][str(tag)]["source"],
                "unreviewed walk "+name)
        if tag==10:
            walk.verify(data.decode(),tag)
        else:
            close(data.decode())
    evidence=dict(reference=LEAN,reviewed=FILES,compiler=build["compiler"],build_elf_sha256=build["elf_sha256"],
                  source_sha256={t:p for t,(_,p) in PINS.items()},formal_equivalence=False,
                  scope="Conditional source lemmas for the two passes, not a linked image theorem",
                  checks=["10 and 12 ordered lookup, accounting, terminal reduction",
                          "12 capped-debt admission, per-step payment, lock and thin decisions",
                          "12 successful close branches, buffer, sides, timestamp, row and header frame",
                          "12 per-position worth identity with forfeited lock"],
                  assumptions=["Distinct roles, stable ordered records, clock, loader and source semantics",
                               "Settlement prefix gives audited debt, margin, paid gain, unpaid balance and pools",
                               "Contract conversions succeed, position value and threshold fit, 1000 * own OI fits",
                               "Flat rows have no units or lock, broke rows are directional without lock or unpaid gain",
                               "Successful arithmetic for close effects"],
                  excludes=["Full admission, all settlement arithmetic, global Sane and history",
                            "Compilation, PC-zero execution, rollback and Lean kernel refinement"])
    out.parent.mkdir(exist_ok=True,parents=True)
    out.write_text(json.dumps(evidence,indent=2)+"\n")
    print("Conditional source checks complete",out)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
