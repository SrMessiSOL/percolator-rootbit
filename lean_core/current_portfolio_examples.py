"""PortfolioText.Examples. The eleven unsigned calls in PortfolioExamples.

Run both passes of the emitted refresh or liquidation body on the loaded
records of PortfolioWorlds, at slot 100. Check the existential predicates
on the visits and compare both passes with Rootbit programs specialized
to these worlds. Assume the loader, distinct writable owned roles, wire
decoding, clock and key/word representation used by current_orders. No
other worlds, transaction histories, compilation or runtime are proved.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import require
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_offer_witness import parse, record
from current_orders import Refresh, INDEX, Q, DEN
from current_walk_call import PINS
from rootbit_observations import observations
import source_walk as walk


def leg(change=0,pool=0,lock=5,last=100,status=0):
    return dict(entry=INDEX-change*10000,pool=pool,lock=lock,last=last,status=status)


WORLDS = {
    "eight":(10,10,[leg() for _ in range(8)]),
    "isPaid":(10,0,[leg(7,10)]),
    "waits":(10,0,[leg(7)]),
    "inPart":(10,0,[leg(7,3,lock=0)]),
    "nets":(10,2,[leg(-9),leg(7,10)]),
    "oldPrice":(10,5,[leg(-3),leg(last=50)]),
    "nextToClaim":(10,5,[leg(lock=0,status=2),leg(-3)]),
    "oneBroke":(12,0,[leg(-9),leg()]),
    "twoBroke":(12,0,[leg(-9),leg(-9)]),
    "ending":(12,0,[leg(-9,status=1,last=50)]),
    "newerBroke":(12,4,[leg(-9),leg(-9)]),
}


class PortfolioWalk(Refresh):
    def call(self,f,args):
        if f=="u8":
            value, = args
            self.guard(0<=value<256)
            return value
        return super().call(f,args)

    def block(self,body):
        for ins in body:
            if ins[0]=="for" and ins[1] in ("look_j","j"):
                _,name,limit,rows = ins
                n = self.expr(limit)
                require(n==len(self.e["books"]) and 0<n<=8,"portfolio book count")
                for i,m in enumerate(self.e["books"]):
                    self.e[name] = i
                    self.e["market"] = m
                    before = self.e.copy()
                    super().block(rows)
                    self.traces[name].append((before,self.e.copy()))
            else:
                super().block([ins])


def start(tag,capital,specs):
    state = dict(tag=tag,books=[])
    record(state,"exchange",key=10,owner=1,lamports=1,size=80,magic=1480934480)
    record(state,"vault",key=13,lamports=1,size=165,tokens=1000)
    record(state,"portfolio",key=12,owner=1,lamports=1,size=904,magic=1330398800,
           exchange=10,capital=capital,locked=sum(s["lock"] for s in specs),
           mm=0,im=0,bankrupt=0)
    for i in range(96):
        state["portfolio",136+i*8] = 0
    for mid,s in enumerate(specs,1):
        m = "m"+str(mid)
        state["books"].append(m)
        # The only resolved position is claim 1.
        side,units,prior = (0,0,4) if s["status"]==2 else (1,Q,0)
        record(state,m,key=100+mid,owner=1,lamports=1,size=472,magic=1347701581,
               mid=mid,dex=10,status=s["status"],short_k=INDEX,long_k=INDEX,
               last=s["last"],age=10,wind_down_slot=0,liquidation=0,move_limit=0,
               mark=Q,mm=0,im=0,minimum=5,front=0,short_oi=units,long_oi=units,
               short_raw=units,long_raw=units,pool=s["pool"],insurance=0,
               gains=prior,lent=0,buffer=0,legs=side)
        row = [1+256*side,mid,100+mid,0,0,0,units,s["entry"],prior,0,0,s["lock"]]
        for j,x in enumerate(row):
            state["portfolio",136+(mid-1)*96+8*j] = x
    return state


def observe(project,name,count,inputs,before,after,success,label):
    def fields(values):
        return {"balances."+k:z.IntVal(v) for k,v in values.items()}
    return observations(project,"portfolio_example_"+name,count,
        {**{k:z.IntVal(v) for k,v in inputs.items()},**fields(before),
         "balances.key":z.IntVal(0)},fields(after),None,success,label+" "+name)


def witness(name,capital,spare,rows):
    a,b = rows[0],rows[-1]
    lack = sum(r["lack"] for r in rows)
    return {
        "eight":len(rows)==8,
        "isPaid":a["paid"]>0,
        "waits":a["paid"]<a["gain"],
        "inPart":0<a["paid"]<a["gain"] and spare<lack<=spare+a["gain"]-a["paid"],
        "nets":a["id"]<b["id"] and capital<a["due"] and b["paid"]>0,
        "oldPrice":a["loss"]>0 and b["side"]!=0 and b["old"],
        "nextToClaim":a["status"]==2 and a["prior"]>0 and b["loss"]>0,
        "oneBroke":a["missing"]>0 and b["missing"]==0 and b["kept"]>0,
        "twoBroke":a["id"]!=b["id"] and min(a["missing"],b["missing"])>0,
        "ending":a["missing"]>0 and a["status"]==1,
        "newerBroke":a["id"]<b["id"] and a["due"]>0 and a["missing"]==0 and b["missing"]>0,
    }[name]


def run(project,body,name,tag,capital,specs,contracts):
    initial = start(tag,capital,specs)
    machine = PortfolioWalk(initial,{},1,100,None)
    machine.traces = {"look_j":[],"j":[]}
    success = machine.run(body)
    require(z.is_true(z.simplify(success)) and not machine.calls,name+" unsigned call refused")
    first,second = machine.traces["look_j"],machine.traces["j"]
    require(len(first)==len(second)==len(specs)==machine.e["active"],name+" coverage")
    gross,total = first[-1][1]["free"],first[-1][1]["debt"]
    spare = max(0,gross-total)
    require(second[0][0]["free"]==gross and second[0][0]["spare"]==spare and
            (gross>=total if tag==10 else gross<total),name+" handoff")
    rows = []
    for i,((p,q),(r,s)) in enumerate(zip(first,second)):
        label = "PortfolioText.Examples "+name+" "+str(i+1)
        m = initial["books"][i]
        base = 136+96*i
        require(p["market"]==r["market"]==m and q["look_base"]==s["base"]==base and
                all(q["look_calc"+str(k)]==s["calc"+str(k)] for k in
                    (1,2,3,4,5,74,76,86,88,109,128,156)),label+" replay")
        side = initial["portfolio",base]>>8
        units = initial["portfolio",base+48]
        entry = initial["portfolio",base+56]
        prior = initial["portfolio",base+64]
        stake = initial["portfolio",base+88]
        status = initial[m+".status"]
        delta = (INDEX-entry)*units//DEN
        margin = initial[m+".minimum"] if side else 0
        gain,loss,used,due,kept,paid = (s["calc"+str(k)] for k in (86,74,76,88,128,156))
        missing = s["calc175"]
        older = sum(x["due"] for x in rows if x["id"]<initial[m+".mid"])
        require(missing==max(0,due-max(0,gross-older)) and
                margin==s["calc109"] and used==min(stake,loss) and
                s[m+".gains"]==gain-paid==s["portfolio",base+64],label+" booking")
        contracts.append(observe(project,"first",4,
            dict(rise=max(delta,0),fall=max(-delta,0),prior=prior,stake=stake,
                 pool=initial[m+".pool"],status=status,margin=margin),
            dict(free=p["free"],debt=p["debt"],gain=0,loss=0,paid=0,kept=0,due=0),
            dict(free=q["free"],debt=q["debt"],gain=gain,loss=loss,paid=paid,
                 kept=kept,due=due),success,label))
        def cash(e,short):
            return dict(free=e["free"],spare=e["spare"],missing=short,
                        locked=e["portfolio",base+88],pool=e[m+".pool"])
        contracts.append(observe(project,"second",2,
            dict(tag=tag,due=due,kept=kept,margin=margin,used=used,paid=paid),
            cash(r,0),cash(s,missing),success,label))
        require((s["portfolio",base]==0)==(missing>0),label+" clear")
        rows.append(dict(id=initial[m+".mid"],side=side,status=status,prior=prior,
                         old=100>initial[m+".last"]+initial[m+".age"],gain=gain,
                         loss=loss,due=due,paid=paid,kept=kept,lack=margin-kept,missing=missing))
    require(gross==capital+sum(max(0,spec["lock"]-row["loss"])-row["kept"]+row["paid"]
                               for spec,row in zip(specs,rows)) and
            total==sum(row["due"] for row in rows),name+" portfolio sums")
    end = machine.e
    for key,start_at in (("locked",224),("mm",208),("im",216)):
        require(end["portfolio."+key]==sum(end["portfolio",start_at+96*i] for i in range(8)),
                name+" "+key)
    require(end["portfolio.capital"]==(end["spare"] if tag==10 else 0) and
            end["portfolio.bankrupt"]==int(tag==12) and witness(name,capital,spare,rows),
            name+" predicate")
    return dict(selector=tag,signers=[],capital=capital,spare=spare,rows=rows)


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    verify_image(build,(project/"program.elf").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    digests,bodies,contracts = {},{},[]
    for tag in (10,12):
        key = str(tag)
        name,pin = PINS[tag]
        row = inventory[key]
        data = (project/name).read_bytes()
        frame = history["selectors"][key]
        digest = sha256(data).hexdigest()
        require(build["compiler"]==CURRENT_COMPILER and build["reference"]==UPSTREAM and
                tag in build["generated"] and row["generated"] and row["output"]==name and
                digest==pin==row["source_sha256"]==build["bindings"][key]["source"]==
                frame["source_sha256"] and not frame["external_calls"] and not frame["closed"],
                "Portfolio examples source binding")
        source = data.decode("ascii")
        walk.parse(source,tag,count_closes=(tag==12))
        require("signer" not in source,"unsigned examples")
        # Same temporary start marker as current_orders, preserving every guard.
        i = source.index("require exchange.lamports")
        bodies[tag] = parse(source[:i]+f"require tag == {tag} else 30\n"+source[i:])[1:]
        digests[key] = digest
    examples = {k:run(project,bodies[tag],k,tag,capital,specs,contracts)
                for k,(tag,capital,specs) in WORLDS.items()}
    return dict(targets=["PortfolioText.Examples"],scope=__doc__,source_sha256=digests,
                selectors=[10,12],examples=examples,contracts=contracts,
                history_proved=False,formal_equivalence=False)
