"""Headline 4f, SettledInTimeLosesInFull.

For one continuing sided position, charge each update of its market at
most InTime.MOST before the rounding division. Bind the move budget,
funding fee, two division numerators, side carries and committed index
words in Op 4. Check the non-update frame over the whole selector set.
Use the triangle inequality and ordinary induction on the update count.
Compare the resulting full loss with the actual ceiling on Ops 10/12.

This is conditional arithmetic over decoded records and the stated
transition cases. It does not prove reachability or compiled execution.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from current_funding import move
from current_price_call import Invocation, absolute
from current_price_history import required_before_writes
from rootbit_observations import observations
from source_price import required, PRICE_LIMIT, UNIT
from source_walk_close import Fragment


RAW = 10**16
POS = 10**6
B = 10000
SCALE = POS*B
NOTIONAL = 10**17
MOST = 1500*NOTIONAL*POS + RAW
INTERVAL = 1229
ZERO = z.IntVal(0)


def fall(a,b):
    return z.If(a>b,a-b,0)


def budget(p):
    m,r = p.before_word,p.reg
    price,change = m(280),m(240)
    speed = z.If(z.And(p.clock-m(288)==1,change>1),change/2,change)
    numerator = p.values["budget_num"]
    cap = numerator/B
    held = z.Or(m(336)>0,m(344)>0)
    delta = absolute(price-p.ix[1,8])
    bigger = z.If(m(320)>m(328),m(320),m(328))
    exposure = p.values["notional_num"]
    domain = z.And(*p.domain,required(p),held,price<=PRICE_LIMIT,change<=1500,
                   0<=exposure,exposure<=MAX*PRICE_LIMIT,
                   0<=numerator,numerator<=PRICE_LIMIT*1500)
    prove("InTime nonempty market price room",
          z.And(domain,p.links["budget"],p.gates["budget"]),z.And(
              p.operands["budget_num"][0]==price,p.operands["budget_num"][1]==speed,
              0<=speed,speed<=1500,r(5)==z.If(p.ix[1,8]>=price,1,0),
              r(31)==delta*B,delta<=cap,r(16)==(cap-delta)*B))
    # The update also restores the notional inequality at the new mark.
    # It is the incoming one at the old price that bounds this update.
    prove("InTime admitted post-update notional",z.And(
          domain,p.links["budget"],p.gates["budget"]),z.And(
          p.operands["notional_num"][0]==bigger,
          p.operands["notional_num"][1]==p.after_word(280),exposure<=NOTIONAL*POS,
          p.after_word(320)==m(320),p.after_word(328)==m(328)))
    # The following step consumes the same fee as the funding calculation.
    fee_num = p.values["funding_num"]
    fee = least(fee_num/UNIT,r(16))
    prove("InTime emitted funding limit",z.And(*p.domain,words(r(16)),
          fee_num>=0,p.links["funding"],p.gates["funding"]),z.And(
              r(113)==fee,0<=r(113),r(113)<=r(16),0<=r(109),r(109)<=1))
    signed = z.If(r(5)==1,r(31),-r(31))+z.If(r(109)==1,r(113),-r(113))
    step = z.And(words(r(5),r(109),r(31),r(113)),r(5)<=1,r(109)<=1,
                 r(31)+r(113)<=cap*B,numerator<=PRICE_LIMIT*1500,p.links["step"])
    prove("InTime shared step at most actual budget numerator",step,z.And(
          r(132)==absolute(signed),r(132)<=cap*B,r(132)<=numerator,
          r(127)>=0,r(127)<=1))


def side(project,p,name,off,offset):
    m,r,w = p.before_word,p.reg,p.after_word
    units = z.Int("position_units")
    oi,raw,k,rem = (m(i+offset) for i in (320,336,304,424))
    after,residue = w(304+offset),w(424+offset)
    num,q,whole = (p.values[name+"_"+v] for v in ("num","q","whole"))
    fraction = num-whole
    win = r(127)==int(name=="long")
    index,credit = move(k,rem,raw,q,fraction,win)
    drop = fall(k,after)
    label = "InTime "+name
    # Keep the units of this particular position independent of
    # contracts. One position can be smaller or larger than the OI.
    bounds = z.And(*p.domain,0<units,units<=raw,oi<=raw,raw<=RAW,
                   words(r(127),r(132)),r(127)<=1,r(132)<=PRICE_LIMIT*1500,
                   0<=num,num<=MAX**2,0<=whole,whole<=MAX**2,
                   words(q,fraction),fraction<raw,q<=r(132))
    trace = z.And(bounds,p.links[name],p.gates[name])
    prove(label+" source product, quotient and residue",trace,z.And(
          p.operands[name+"_num"][0]==oi,p.operands[name+"_num"][1]==r(132),
          p.operands[name+"_q"][0]==num,p.operands[name+"_q"][1]==raw,
          p.operands[name+"_whole"][0]==q,p.operands[name+"_whole"][1]==raw,
          r(146+off)==q,r(149+off)==fraction,after==index,residue==credit,
          words(after,residue),residue<raw,drop<=q+1,drop<=q+fraction),
          timeout_ms=60_000)
    # Project the preceding equalities, avoiding a second interpretation
    # of the guards when comparing the Rootbit arithmetic on each path.
    same = z.And(bounds,after==index,residue==credit,words(after,residue))
    return observations(project,"settled_price_side",4,
        {"balances.key":p.meta["market"]["key"],"balances.index":k,
         "balances.residue":rem,"balances.drop":ZERO,"units":units,"raw":raw,
         "quotient":q,"fraction":fraction,"wins":z.If(win,1,0)},
        {"balances.index":after,"balances.residue":residue,"balances.drop":drop},
        None,same,label+" index and carry")


def down_most():
    # The real relaxation covers all integral assignments. The open
    # notional in Limits refers to the old price, not the new mark.
    price,speed,step,oi,bigger = z.Reals("price speed step oi bigger")
    prove("InTime notional and speed",z.And(
          0<=price,0<=speed,speed<=1500,0<=step,step<=price*speed,
          0<=oi,oi<=bigger,bigger*price<=NOTIONAL*POS),
          oi*step<=MOST-RAW,"QF_NRA")
    raw,q,frac,n = z.Reals("raw quotient fraction numerator")
    prove("InTime quotient bounded by shared step",
          z.And(0<=oi,oi<=raw,raw>0,step>=0,q>=0,frac>=0,oi*step==q*raw+frac),
          q<=step,"QF_NRA")
    units,drop = z.Reals("units drop")
    # Even charging one full rounding unit on every contract suffices.
    prove("InTime one position after carry",
          z.And(0<units,units<=raw,raw<=RAW,q>=0,0<=drop,drop<=q+1,
                n==q*raw+frac,frac>=0,n<=MOST-RAW),
          units*drop<=MOST,"QF_NRA")


def history_bound():
    # The same side, units and settled index are used at all entries.
    start,before,after,u = z.Reals("start before after units")
    prove("InTime fall triangle",u>0,
          u*fall(start,after)<=u*fall(start,before)+u*fall(before,after),"QF_NRA")
    prove("InTime no update",z.And(u>0,after==before),
          u*fall(before,after)==0,"QF_NRA")
    prove("InTime settled initially",z.And(u>0,start==before),
          u*fall(start,before)==0,"QF_NRA")
    n,spent,extra,total = z.Ints("count spent extra total")
    for update in (0,1):
        prove("InTime append update="+str(update),z.And(
              n>=0,spent>=0,spent<=n*MOST,extra>=0,extra<=update*MOST,
              total>=0,total<=spent+extra),total<=(n+update)*MOST)
    require(MOST==150000000000000000000000000+RAW and MOST%SCALE==0 and
            INTERVAL*MOST<=MAX*SCALE,"InTime total constant")
    signed = z.Int("signed_product")
    prove("InTime 1229 updates and signed Euclidean division",z.And(
          n>=0,n<=INTERVAL,total>=0,total<=n*MOST,signed>= -total),
          z.And((total+SCALE-1)/SCALE<=MAX,signed/SCALE>= -MAX))
    prove("InTime signed product from fall",u>0,
          u*(after-start)>= -u*fall(start,after),"QF_NRA")


def booking(project,sources):
    def visits(tag):
        return [""]+[s.strip().replace("look_","") for s in sources[tag].splitlines()]
    lines = visits(10)
    for tag,at in ((10,685),(12,681)):
        other = visits(tag)
        require(lines[47:216]==other[47:216]==other[at:at+169],
                "InTime walk visit "+str(tag))
    require(lines[47:50]==[
          "let calc1:u64 = load8(portfolio, base + 1)",
          "let calc2:u64 = load64(portfolio, base + 48)",
          "let calc3:u64 = load64(portfolio, base + 56)"] and
          lines[57:59]==["let calc8:u64 = market.short_k","let calc9:u64 = market.long_k"],
          "InTime position and market operands")
    s,entry,long,short = z.Ints("side settled_index long_k short_k")
    chosen = z.If(s==1,long,short)
    index = Fragment(lines[52:56]+lines[59:63]+lines[87:95],
                     {1:s,3:entry,8:short,9:long})
    diff = Fragment(lines[159:175],{3:entry,25:index[25]})
    prove("InTime emitted settlement fall",z.And(words(s,entry,long,short),s!=0),
          z.And(index.ok,index[25]==chosen,diff.ok,diff[52]==fall(entry,chosen)))
    # The exact widened product has three uses: the high word guard,
    # the division, and the low-word check for a nonzero residue.
    term = "u128(calc2) * u128(calc52)"
    span = lines[175:216]
    require(sum(line.count(term) for line in span)==3,"InTime loss products")
    x,count = z.Ints("fall_product updates")
    f = Fragment([line.replace(term,"u128(product)") for line in span],{"product":x})
    bound = z.And(0<=count,count<=INTERVAL,0<=x,x<=count*MOST)
    charge = (x+SCALE-1)/SCALE
    prove("InTime no clipping in the generated booking",bound,z.And(
          f.ok,f[54]==0,f[57]==x/SCALE,f[65]==charge,charge<=MAX))
    return observations(project,"settled_price_booking",4,
          {"balances.key":ZERO,"balances.loss":ZERO,"updates":count,
           "whole":x/SCALE,"leftover":x%SCALE},
          {"balances.loss":f[65]},None,bound,"InTime full ceiling in both visits of 10 and 12")


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    rows = history["selectors"]
    require(build["compiler"]==history["compiler"]==CURRENT_COMPILER and
            build["reference"]==history["reference"]==UPSTREAM and sorted(map(int,rows))==TAGS,
            "InTime history binding")
    hashes,sources = {},{}
    writers = []
    for tag in TAGS:
        key = str(tag)
        frame,row = rows[key],inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and row["linked_only"]==(tag in (19,26,27)) and
                row["source_sha256"]==build["bindings"][key]["source"]==
                frame["source_sha256"]==digest,"InTime source "+key)
        hashes[key] = digest
        if tag in (2,4,10,12):
            sources[tag] = raw.decode("ascii")
        if any(lo<320 and hi>304 for _,lo,hi in frame["market_write_ranges"]):
            writers.append(tag)
    require(writers==[2,4] and required_before_writes(sources[2],"require market.magic == 0 else 33"),
            "InTime only 4 may write a continuing index")
    p = Invocation(sources[4])
    budget(p)
    down_most()
    contracts = [side(project,p,"long",0,0),side(project,p,"short",37,8)]
    history_bound()
    contracts.append(booking(project,sources))
    return dict(target="Headline.SettledInTimeLosesInFull",scope=__doc__,contracts=contracts,
                source_sha256=hashes,index_writers=writers,max_updates=INTERVAL,
                maximum_scaled_fall_per_update=MOST,scale=SCALE,
                history_proved=False,formal_equivalence=False,
                assumptions=[
                    "Sane, with a live sided position of positive units bounded by the same side's raw basis",
                    "Positions.Limits at each update, including the old open notional, raw and move bounds",
                    "Settled initially, Unsettled after entries with the same market, side, units and entryK",
                    "Exact widened products and Euclidean quotient cuts, clock, checked scalar semantics and stable visits",
                    "The current_price_history frames, disjoint records, rollback, isolation, preservation on time and reap",
                    "Every successful write to this continuing market by 4 is counted by UpdatesPrice",
                    "Ordinary induction over the verified transition cases. No proof of EntryStep or Reached"])
