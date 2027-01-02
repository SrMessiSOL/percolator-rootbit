"""Trade.ExactCost, BothGainsOrNone and NoHiddenLoss on the generated fill and finish blocks.

Assume Sane records, the ABI, the ordered and distinct positions of the
successful traversal, bounded indexed loads and stores, and unchanged
unvisited rows. Each traded position is visited once. The two share results
before clipping are the audit's saturated positive and negative market
results. Active status, pool funding and recalculated margins arrive from
the preceding callbacks. Fees and price differences use current_trading.
Check loss booking, joint payment, freed cash, direction, the carried totals,
top-ups and final header writes. The proof is local to the generated source
model. It does not prove the index conversions, funding eligibility, complete
trade admission, external effects, compilation or a reachable-history theorem.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_trading import block, carried, chunk, common, observe
from source_offer import PINS, shape


def booking(project,tag,shared,i):
    # The maker need not be the seller. For Op 23 these four fields were
    # selected by calc48 before the common buyer/seller calculation.
    held = ("step_read_31","step_read_38")[i] if tag==11 else (55,62)[i]
    gain = ("step_read_28","step_read_35")[i] if tag==11 else (52,59)[i]
    delta = 52*i
    owed, prior, lock, won, lost = z.Ints("old_owed old_gain own_lock positive negative")
    inputs = {("step_read_8" if i==0 else 114):owed,gain:prior,held:lock,
              85+delta:won,101+delta:lost}
    # The removed middle section moves the collected loss into the market.
    # Its writes are disjoint from these three position words.
    p = block(chunk(shared,103+delta,50)+chunk(shared,121+delta,18),inputs)
    bounded = z.And(words(owed,prior,lock,won,lost),prior<=owed)
    clipped = least(won,MAX-z.If(owed>=prior,owed,prior))
    result = clipped-lost
    net = prior+result
    pending = z.If(net<0,0,net)
    debt = z.If(net+lock<0,-net-lock,0)
    label = f"Trade {tag} booking {i}"
    prove(label,bounded,z.And(p.ok,p[106+delta]==clipped,p[122+delta]==pending,
          p[123+delta]==debt,p[114+delta]+prior==owed+pending,
          p[121+delta]+p[122+delta]==lock+prior+result+debt))
    return observe(project,"trade_booking",2,dict(won=clipped,lost=lost),
                   dict(locked=lock,unpaid=prior),
                   dict(locked=p[121+delta],unpaid=p[122+delta],debt=p[123+delta]),bounded,label)


def gains(project,tag,shared):
    a,b,x,y,owed,funds,active,pool,buffer,lent = z.Ints(
        "gain_a gain_b cash_a cash_b total_owed funds active pool buffer lent")
    both = shared.index(f"require calc122 <= {MAX} - calc174 else 34")
    p = block(shared[both:both+2]+chunk(shared,195,80),
              {122:a,174:b,121:x,173:y,166:owed,194:funds,4:active,180:pool,178:buffer,181:lent})
    domain = z.And(words(a,b,x,y,owed,funds,pool,buffer,lent),a+b<=owed,
                   z.Or(active==0,active==1),p.ok)
    pay = z.And(active==1,owed<=funds)
    prove(f"Trade {tag} joint gains",domain,z.And(
        p[213]==z.If(pay,0,a),p[214]==z.If(pay,0,b),
        p[211]+p[213]==x+a,p[212]+p[214]==y+b,p[203]+a+b==owed+p[213]+p[214]))
    require("market.totalPosPnl = calc203" in shared,"total gains store")
    return observe(project,"trade_joint_gains",3,dict(active=active,funds=funds),
        dict(left_cash=x,right_cash=y,left_gain=a,right_gain=b,owed=owed),
        dict(left_cash=p[211],right_cash=p[212],left_gain=p[213],right_gain=p[214],owed=p[203]),
        domain,f"Trade {tag} BothGainsOrNone")


def place(tag,shared,i):
    lock,money,mm = z.Ints("own_lock money maintenance")
    held = ("step_read_31","step_read_38")[i] if tag==11 else (55,62)[i]
    off = 40*i
    p = block(chunk(shared,455+off,18),{held:lock,211+i:money,443+off:mm})
    prove(f"Trade {tag} lock and release {i}",words(lock,money,mm),z.And(
        p.ok,p[457+off]==least(least(lock,money),mm),p[457+off]+p[458+off]==money))


def handoff(tag,lines):
    # Check both directions of the matcher as well as the direct case.
    carried(lines,tag)
    if tag==23:
        for dest,a,b in ((52,"step_read_28","step_read_35"),(55,"step_read_31","step_read_38"),
                         (59,"step_read_35","step_read_28"),(62,"step_read_38","step_read_31"),
                         (545,"calc242","calc243"),(548,"calc486","calc526"),
                         (549,"calc152","calc204"),(550,"calc487","calc527"),
                         (561,"calc243","calc242"),(564,"calc526","calc486"),
                         (565,"calc204","calc152"),(566,"calc527","calc487")):
            require(chunk(lines,dest,6)[1:]==["if calc48 == 1",f"calc{dest} = {a}",
                    "else",f"calc{dest} = {b}","end"],"matcher position order")
    for i,(name,side) in enumerate((("bid","T"),("ask","M"))):
        require(f"let input_cap{side}:u64 = {name}.cash" in lines,"cash input")
        for at,ref in ((64,28),(88,31)):
            require(f"let step_read_{ref+7*i}:u64 = load64({name}, step_row_{i} + {at})" in lines,
                    "initial gain or lock")
        gain,lock,debt,freed = ((213+i,457+40*i,123+52*i,458+40*i) if tag==11
                               else tuple(n+16*i for n in (545,548,549,550)))
        for at,number in ((64,gain),(88,lock)):
            require(f"store64(tail({name}), step_tail_{i} + {at}, calc{number})" in lines,
                    "gain or lock store")
        for index,(key,operand) in enumerate((("d",debt),("f",freed))):
            field = key+side
            result = (544 if tag==11 else 604)+8*i+index
            addition = f"let calc{result}:u64 = st_{field} + calc{operand}"
            pos = lines.index(addition)
            require(lines[pos-1]==f"require st_{field} <= {MAX} - calc{operand} else 34"
                    and f"let step_carry_{field}:u64 = calc{result}" in lines[pos:],"debt or freedom")
        for key in "dfgp":
            field = key+side
            require(f"var st_{field}:u64 = 0" in lines and f"st_{field} = step_carry_{field}" in lines,
                    "running sum "+field)


def topup(project,tag,lines,i,name):
    prefix = "finish"+str(i)
    off = 16*i
    state = "finishstate"+str(1+5*i)
    start = lines.index(f"let calc{9+off}:u64 = load64({name}, 224 + {prefix}pos)")
    for j,at in enumerate((224,208,184,200)):
        require(lines[start+j]==f"let calc{9+off+j}:u64 = load64({name}, {at} + {prefix}pos)",
                "lock top-up read")
    cash,lock,mm,raw,gain = z.Ints("cash locked mm raw unpaid")
    body = lines[start+4:start+48]
    require(lines[start+48:start+56]==[
        f"store64(tail({name}), {prefix}pos + 88, calc{18+off})",
        f"if calc{23+off} == 1",f"for {prefix}clear in 0..12",
        f"store64(tail({name}), {prefix}pos + {prefix}clear * 8, 0)","done","end",
        f"let calc{24+off}:u64 = calc{16+off}",f"{state} = calc{24+off}"],"final position stores")
    p = block(body,{state:cash,9+off:lock,10+off:mm,11+off:raw,12+off:gain})
    domain = z.And(words(cash,lock,mm,raw,gain),lock<=mm)
    more = least(mm-lock,cash)
    after = p[18+off]
    cleared = p[23+off]==1
    free = p[16+off]
    label = f"Trade {tag} NoHiddenLoss {name}"
    prove(label+" flag operands",domain,z.And(*p.flags))
    prove(label,domain,z.And(p.ok,after==lock+more,free==cash-more,
          z.Or(free==0,after==mm),after<=mm,
          cleared==z.And(after==0,raw==0,gain==0)))
    return observe(project,"trade_top_up",3,dict(margin=mm),
        dict(capital=cash,locked=lock,unpaid=gain),
        dict(capital=free,locked=z.If(cleared,0,after),unpaid=z.If(cleared,0,gain)),domain,label)


def sums(lines,i,name):
    prefix = "finish"+str(i)
    expected = [f"var {prefix}sum{col}:u64 = 0" for col in range(3)]
    expected.append(f"for {prefix}index in 0..8")
    for j,at in enumerate((224,208,216)):
        expected.extend([f"let {prefix}part{j}:u64 = load64({name}, {at} + {prefix}index * 96)",
                         f"require {prefix}sum{j} <= {MAX} - {prefix}part{j} else 34",
                         f"{prefix}sum{j} = {prefix}sum{j} + {prefix}part{j}"])
    expected.append("done")
    start = lines.index(expected[0])
    require(lines[start:start+len(expected)]==expected,"aggregate reduction")
    state = "finishstate"+str(4*i if name in ("taker","loser") else 1+5*i)
    stores = [f"{name}.cash = {state}"]+[f"{name}.{field} = {prefix}sum{j}"
                                      for j,field in enumerate(("locked","mm","im"))]
    require([s for s in lines if s.startswith(name+".")]==stores,"final header")
    # Unroll checked accumulation of the eight locks. Exactly the same
    # reduction, at the other offsets, computes the two margin totals.
    cells = z.IntVector(name+"_locks",8)
    value = z.IntVal(0)
    valid = []
    for cell in cells:
        valid.append(value<=MAX-cell)
        value = value+cell
    prove("Trade "+name+" final sums",words(*cells),
          z.And(z.And(*valid)==(z.Sum(cells)<=MAX),value==z.Sum(cells)))
    return value,z.And(words(*cells),*valid)


def finish(project,tag,lines,i,name,side):
    state = "finishstate"+str(1+5*i)
    start = lines.index(f"require input_cap{side} >= st_d{side} else 107")
    capital,d,f,g,p = z.Ints("capital debt freed received paid")
    body = [re.sub(r" else (107|108)$"," else 34",s) for s in lines[start:start+8]]
    acc = {"st_"+k+side:v for k,v in zip("dfgp",(d,f,g,p),strict=True)}
    calc = block(body,{"input_cap"+side:capital,**acc})
    free = calc[4+4*i]
    require(f"var {state}:u64 = calc{4+4*i}" in lines,"post-settlement capital")
    require([s for s in lines if s.startswith(state+" = ")]==
            [f"{state} = calc{24+16*i}"],"only the checked top-ups may debit free cash")
    old = words(capital,d,f,g,p)
    available = capital-d+f+g
    prove(f"Trade {tag} {name} settles before paying",old,z.And(
        calc.ok==z.And(capital>=d,available<=MAX,p<=available),
        z.Implies(calc.ok,free==available-p)))
    # Each top-up just proved adds the amount it deducts from capital.
    # This is the prefix induction for an arbitrary next touched row.
    initial,spent,more = z.Ints("locks_after_fills already_allocated next_top_up")
    prefix = z.And(old,calc.ok,words(initial,spent,more),spent<=free,more<=free-spent)
    prove(f"Trade {tag} {name} top-up step",prefix,
          z.And((free-spent)-more==free-(spent+more),initial+spent+more==initial+(spent+more),
                z.Implies(free-spent==0,more==0)))
    final_locks,row_domain = sums(lines,i,name)
    domain = z.And(old,calc.ok,row_domain,words(initial,spent),spent<=free,final_locks==initial+spent)
    final_cash = free-spent
    # For every traded position, booking, joint payment and placement give
    # kept + released + pending = prior lock + prior gain + result + debt.
    # Untouched positions have zero changes. Sum over the eight physical
    # rows. The pending gains and the signed result have no aggregate u64 cap.
    terms = [z.IntVector(name+"_"+k,8) for k in ("prior_lock","prior_gain","kept","pending",
                                                  "booked","debt","release","gets","pays")]
    locks,gains,kept,pending,booked,debts,release,gets,pays = map(z.Sum,terms)
    ledger = [a+b+r+due==k+u+rel for a,b,k,u,r,due,rel,_,_ in zip(*terms,strict=True)]
    covered = z.And(domain,*ledger,locks>=0,gains>=0,pending>=0,
                    initial==kept,d==debts,f==release,g==gets,p==pays)
    prove(f"Trade {tag} {name} ExactCost equity",covered,
          final_cash+final_locks+pending==capital+locks+gains+booked-(pays-gets))
    return observe(project,"trade_equity",2,
        dict(debt=d,freed=f,received=g,paid=p,allocated=spent),
        dict(capital=capital,locked=initial),dict(capital=final_cash,locked=final_locks),
        domain,f"Trade {tag} {name} final header")


def margins(project,tag,lines,i,name):
    capital,locked,mm,im,counts,credit,g,p = z.Ints("capital locked mm im counts credit got payment")
    inputs = {"finishstate4":counts,"finishstate"+str(1+5*i):capital,
              "finishstate"+str(2+5*i):g,"finishstate"+str(3+5*i):p,
              "finishstate"+str(10+i):credit}
    for j,x in enumerate((locked,mm,im)):
        inputs[f"finish{i}sum{j}"] = x
    start = lines.index("let calc41:u64 = finishstate4 % 65536")
    middle = lines.index("let calc63:u64 = finishstate4 / 65536")
    end = lines.index("bid.cash = finishstate1")
    checks = lines[start:middle] if not i else lines[middle:end]
    body = [re.sub(r" else (106|107)$"," else 34",s) for s in checks]
    q = block(body,inputs)
    need = (counts/(2**(16*i)))%65536 != 0
    stale = (counts/(2**(32+i)))%2
    domain = words(*inputs.values())
    expected = z.And(capital+locked<=MAX,
        z.Implies(z.Or(need,g<p),z.And(stale==0,locked==mm)),
        z.Implies(need,im<=capital+locked+credit))
    prove(f"Trade {tag} {name} final margin guards",domain,q.ok==expected)
    fields = dict(capital=capital,locked=locked,mm=mm,im=im)
    return observe(project,"trade_margin",1,
        dict(needs_initial=z.If(need,1,0),stale=stale,received=g,paid=p,credit=credit),
        fields,fields,z.And(domain,q.ok),f"Trade {tag} {name} MoreNeedsAll")


def verify(project):
    meta = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(meta,(project/"program.elf").read_bytes())
    require(meta["reference"]==UPSTREAM and meta["compiler"]==CURRENT_COMPILER,"trade build")
    reports = {}
    for tag in (11,23):
        key = str(tag)
        module,pin = PINS[tag]
        row = inventory[key]
        name = module.lower()+".root"
        raw = (project/name).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and row["output"]==name and row["entry"]==module+".entry"
            and digest==pin==row["source_sha256"]==meta["bindings"][key]["source"],"equity binding "+key)
        source = raw.decode("ascii")
        shape(tag,source)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        handoff(tag,lines)
        shared = common(tag,lines)
        suffix = lines[lines.index("require input_capT >= st_dT else 107"):]
        final = [s.replace("finishcalc","calc") for s in suffix]
        contracts = [gains(project,tag,shared)]
        for i,(role,side) in enumerate((("bid","T"),("ask","M"))):
            place(tag,shared,i)
            contracts.append(booking(project,tag,shared,i))
            contracts.append(topup(project,tag,final,i,role))
            contracts.append(finish(project,tag,final,i,role,side))
            contracts.append(margins(project,tag,final,i,role))
        reports[key] = dict(source_sha256=digest,contracts=contracts)
    return dict(scope=__doc__,selectors=reports,formal_equivalence=False,
                assumptions=["Supplied market win and loss shares and pool funds",
                             "Packed need counts, stale-price flags and available credit from earlier stages",
                             "One distinct record per traded position with sane initial sums"])
