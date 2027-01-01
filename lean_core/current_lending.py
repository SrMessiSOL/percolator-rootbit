"""Never 7 and Headline 4e on the market projection of successful generated visits.

Check each repayment and each advance on arbitrary intermediate words.
Repayments preserve the sum of insurance and outstanding advances and
can only decrease the latter. The central section checks even the case
where the starting loan already exceeds the ceiling. Only an increase
is conditional on the new ceiling, as in LendsOnlyUpToTheLimit.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from rootbit_observations import observations
from source_walk import layout
from source_walk_close import Fragment


def section(lines, start, stop):
    i = lines.index(f"var calc{start}:u64 = 0")
    return lines[i:lines.index(f"var calc{stop}:u64 = 0",i+1)]


def repay(lines, cash, lent, post, other):
    # Independent cuts let each payer contribute an arbitrary word.
    a,b = z.Ints("prior_cash prior_lent")
    env = {cash:a,lent:b,**{n:z.Int("in_"+str(n)) for n in other}}
    p = Fragment(lines,env)
    require(not p.flags and not p.stale,"unsupported repayment")
    i,j = post
    prove("repayment "+str(post),z.And(words(*env.values()),p.ok),
          z.And(p[j]<=b,p[i]+p[j]==a+b))
    # Every collection replenishes the advance before it can add to
    # realizedPool. In each of these sections the pool result is j-1.
    pool = env[other[-1] if i==170 else other[1]]
    prove("Lending repayment "+str(post),
          z.And(words(*env.values()),p.ok,z.Or(pool==0,b==0)),
          z.And(z.Or(p[j-1]==0,p[j]==0),p[j-1]>=pool))


def wire(tag,lines):
    walk = tag in (10,12)
    field = "lent" if walk else "insFronted"
    rate = "front" if walk else "maxFrontBps"
    header, = [s for s in lines if " market owned " in s and s.startswith("account ")]
    size,f = layout(header,header.split(" market owned ")[0]+" market owned ")
    require(size==472 and f[rate]==(6,2) and f["insurance"]==(368,8)
            and f[field]==(384,8),"lending offsets")
    i,j = {10:(170,173),12:(299,300)}.get(tag,(202,206))
    for name,n in (("insurance",i),(field,j)):
        prefix = "market."+name+" = "
        require([s for s in lines if s.startswith(prefix)]==[prefix+"calc"+str(n)],
                "lending store "+name)
    name = "pool" if walk else "realizedPool"
    target = {10:172,12:298}.get(tag,205)
    require([s for s in lines if s.startswith("market."+name+" = ")]==
            [f"market.{name} = calc{target}"],"realized pool store")
    if walk:
        at = lines.index("var calc23:u64 = 0")
        require(lines[at+1:at+4]==["if calc7 == 0","calc23 = 1","end"] and
                lines.count("let calc7:u64 = u64(market.status)")==1,"walk active flag")
        reads = ["let calc22:u64 = u64(market.front)",
                 "let calc33:u64 = market.insurance","let calc35:u64 = market.lent"]
        repay(section(lines,79,85),33,35,(81,84),(76,32))
        repay(section(lines,166,174),154,158,(170,173),("free",88,157))
        if tag==12:
            repay(section(lines,239,245),170,173,(241,244),(237,172))
            # Project the paired writes in both nested conditionals.
            pairs = [(lines[k-1],s,lines[k+1]) for k,s in enumerate(lines)
                     if s.startswith(("calc282 = ","calc299 = "))]
            require(pairs==[("calc298 = calc172","calc299 = calc170","calc300 = calc173"),
                            ("calc281 = calc172","calc282 = calc170","calc283 = calc173"),
                            ("calc281 = calc243","calc282 = calc241","calc283 = calc244"),
                            ("calc298 = calc281","calc299 = calc282","calc300 = calc283")],"close repayment joins")
    else:
        at = lines.index("var calc4:u64 = 0")
        require(lines[at-2:at+4]==["let calc2:u64 = r17 / 4294967296",
                "let calc3:u64 = calc2 % 256","var calc4:u64 = 0",
                "if calc3 == 0","calc4 = 1","end"],"trade active flag")
        reads = ["let r7:u64 = market.insurance","let r9:u64 = market.insFronted",
            "let r17:u64 = u64(market.marker) + u64(market.status) * 4294967296 + "
            "u64(market.pad) * 1099511627776 + u64(market.maxFrontBps) * 281474976710656",
            "let calc1:u64 = r17 / 281474976710656"]
        repay(section(lines,116,121),"r7","r9",(117,120),(112,"r6"))
        repay(section(lines,125,132),117,120,(126,129),(123,119))
        repay(section(lines,168,173),126,129,(169,172),(164,128))
        repay(section(lines,177,183),169,172,(178,181),(175,171,122,174))
    require(all(lines.count(s)==1 for s in reads),"lending input wires")


def visit(project,tag,raw):
    delta = {15:159,23:29}.get(tag,0)
    def rename(m):
        n = int(m[1])
        if 5 <= n < delta+110:
            return "earlier"+str(n)
        return "calc"+str(n-delta if n>=delta+110 else n)
    lines = [re.sub(r"\bstep_fn2_calc(\d+)\b",rename,s.strip()).replace("step_read_","r")
             for s in raw.decode("ascii").splitlines()]
    wire(tag,lines)
    a,b,pool,total,claim,live,cap = z.Ints("cash lent pool total claim live cap")
    if tag in (10,12):
        block = section(lines,129,159)
        env = {81:a,84:b,83:pool,78:total,86:claim,23:live}
        base,rate,i,j = 132,22,154,158
    else:
        block = section(lines,183,207)
        env = {178:a,181:b,180:pool,166:total,182:claim,4:live}
        base,rate,i,j = 186,1,202,206
    # Split the symbolic product from the linear repayment proof.
    # Keep the emitted fit check even for rates above 10000.
    op = f"let calc{base+1}:u128 = u128(calc{base}) * u128(calc{rate}) / u128(10000)"
    require(block.count(op)==1,"lending cap quotient")
    cut = block.index(op)
    wide = z.Int("wide_product")
    quotient = Fragment([f"let calc{base+1}:u128 = u128(product) / u128(10000)",
                         block[cut+1],block[cut+2]],{"product":wide})
    q = wide/10000
    prove("successful checked ceiling "+str(tag),z.And(wide>=0,wide<=MAX*65535),
          z.And(quotient.ok==(q<=MAX),z.Implies(quotient.ok,quotient[base+2]==q)))
    block[cut] = f"let calc{base+1}:u128 = u128(quotient)"
    p = Fragment(block,{**env,"quotient":cap})
    require(not p.flags and not p.stale,"unexpected lending arithmetic")
    dom = z.And(words(*env.values(),cap),p.ok)
    label = "Never.LendsOnlyUpToTheLimit "+str(tag)
    prove(label+" visit",dom,z.And(p[base]==least(a+b,MAX),
        p[i]+p[j]==a+b,z.Implies(p[j]>b,p[j]<=cap)))
    from current_trading import observe
    paid = p[150 if tag in (10,12) else 198]
    sane = z.And(dom,claim<=total,live<=1,z.Or(pool==0,b==0))
    prove("Positions.Lending payout "+str(tag),sane,z.And(
        z.Or(p[j-1]==0,p[j]==0),z.Implies(z.And(cap==0,b==0),p[j]==0),
        z.Implies(live==0,p[j]==b)))
    lending = observe(project,"sane_lending",2,dict(paid=paid,ceiling=cap),
                      dict(pool=pool,lent=b),dict(pool=p[j-1],lent=p[j]),sane,
                      "Sane payment before new advances "+str(tag))
    from current_backed import payment
    backed = payment(project,tag,p,dom,pool,a,b,cap,total,claim)
    # Compose any repayments on either side of this section. They
    # preserve the base used for the ceiling on the final state.
    before,after,key = z.Ints("repaid_first repaid_last market_key")
    old_cash,old_lent = a-before,b+before
    cash,lent = p[i]+after,p[j]-after
    active = z.And(dom,words(before,after,old_cash,old_lent,cash,lent),
                   lent>old_lent,key>=0,key<2**256)
    prove(label+" final ceiling base",active,p[base]==least(cash+lent,MAX))
    total = z.And(dom,words(before,after,old_cash,old_lent,cash,lent),
                  key>=0,key<2**256,live<=1)
    prove("CrossMarginBufferStays "+str(tag),total,
          z.And(cash+lent==old_cash+old_lent,z.Implies(live==0,cash>=old_cash)))
    cross = observations(project,"cross_total",2,
            {"balances.key":key,"balances.cash":old_cash,"balances.lent":old_lent,
             "active":live,"advance":z.If(lent>old_lent,lent-old_lent,0),
             "repaid":z.If(old_lent>lent,old_lent-lent,0)},
            {"balances.cash":cash,"balances.lent":lent},None,total,
            "Headline.CrossMarginBufferFallsOnlyByItsKey "+str(tag))
    return lending, backed, cross, observations(project,"lending_limit",3,
            {"balances.key":key,"balances.cash":old_cash,"balances.lent":old_lent,
             "ceiling":cap,"increase":lent-old_lent},
            {"balances.cash":cash,"balances.lent":lent},None,active,label)


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,
            "lending project binding")
    selectors = history["selectors"]
    require(set(selectors)==set(map(str,TAGS)) and history["reference"]==UPSTREAM
            and history["compiler"]==CURRENT_COMPILER,"complete market frames")
    base,rate = z.Reals("base rate")
    prove("checked u128 lending numerator",z.And(0<=base,base<=MAX,0<=rate,rate<=65535),
          z.And(0<=base*rate,base*rate<=MAX*65535,base*rate<2**128),"QF_NRA")
    marker,status,pad,bps = z.Ints("marker status pad bps")
    packed = marker+status*2**32+pad*2**40+bps*2**48
    prove("market rate extraction",z.And(marker>=0,marker<2**32,
          status>=0,status<256,pad>=0,pad<256,bps>=0,bps<65536),
          z.And(words(packed),packed/2**48==bps))
    # Split the quotient and the byte extraction so the second proof
    # needs no reasoning about the low four bytes of the marker.
    high = z.Int("high_bytes")
    bounds = z.And(marker>=0,marker<2**32,status>=0,status<256,high>=0)
    word = marker + status*2**32 + high*2**40
    prove("market status quotient",bounds,word/2**32==status+high*256)
    prove("market status byte",bounds,(status+high*256)%256==status)
    prove("market status decomposition",z.And(bounds,high==pad+256*bps),word==packed)
    writers = {int(k) for k,row in selectors.items()
               if any(lo<392 and hi>384 for _,lo,hi in row["market_write_ranges"])}
    require(writers=={2,10,11,12,15,16,23},"loan writer set")
    for lo,hi,expected in ((360,368,writers|{17}),(408,424,{2,16})):
        affected = {int(k) for k,row in selectors.items()
                    if any(a<hi and b>lo for _,a,b in row["market_write_ranges"])}
        require(affected==expected,"Lending writer "+str((lo,affected)))
    # Resolution clears the loan and fixes the bounded payout fraction
    # checked in current_covered. Claim runs only after resolution.
    # Initialization zeroes all four words in the 16-word segment.
    from current_backed import verify as gain_history
    backed = gain_history(project,history)
    contracts = []
    for tag in sorted(writers):
        k = str(tag)
        row = rows[k]
        raw = (project/row["output"]).read_bytes()
        require(row["generated"] and sha256(raw).hexdigest()==row["source_sha256"]==
                build["bindings"][k]["source"]==selectors[k]["source_sha256"],
                "loan source "+k)
        if tag==2:
            require(b"market.magic == 0" in raw and b"for word in 0..16" in raw and
                    b"store64(market.empty, word * 8, 0)" in raw,"creation only")
        elif tag==16:
            require([s.strip() for s in raw.splitlines() if s.strip().startswith(
                b"market.fronted = ")]==[b"market.fronted = 0"],"loan reset")
        else:
            require(all(lo>=8 or hi<=6 for _,lo,hi in selectors[k]["market_write_ranges"]),
                    "rate preserved")
            contracts.extend(visit(project,tag,raw))
    return dict(scope=__doc__+"\n"+backed["scope"],gain_history=backed,
                targets=["Never.LendsOnlyUpToTheLimit","Headline.CrossMarginBufferFallsOnlyByItsKey",
                         "Headline.KeepsSane","Headline.StaysSane",backed["target"]],
                writers=sorted(writers),contracts=contracts,
                assumptions=["Successful ordered non-aliasing market visits and stable identities",
                             "Valid prior markets have nonzero magic, matcher preserves markets",
                             "Generated control flow and frame, exact checked u128 product and division"],
                formal_equivalence=False)
