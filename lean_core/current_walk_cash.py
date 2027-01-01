"""Never.RecordsFollowTheVault, local transfer of owedByAll on 10 and 12.

For a successful ordered portfolio walk the affected set is the portfolio
and each visited market, once. Market rewards are framed. The other three
market pots plus portfolio capital and locks sum to the same natural number
before and after. Both selectors have no vault access. This is a cut proof
on the generated callbacks and their outer loops, not history induction.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_walk import writes
from rootbit_observations import observations
from source_walk_close import Fragment
import source_walk as walk


PINS = {
    10:"aa2e4a3ac0bba2591d5f07ac25f80de91c025a6e8fe6bc712e2048a8003a0b34",
    12:"5586e3a4fe3d9c9f7a35d40d46f7c4d418f383cdf48f20a3c1adce72e4067765",
}
ZERO = z.IntVal(0)


def observe(project,tag,stage,domain,inputs,old,new):
    key = z.Int("market_key")
    def fields(values):
        return {"balances."+k:v for k,v in values.items()}
    return observations(project,"walk_cash_"+stage,2,
             {"balances.key":key,**inputs,**fields(old)},fields(new),None,
             z.And(domain,0<=key,key<2**256),"RecordsFollowTheVault "+str(tag)+" "+stage)


def section(lines,start,stop):
    i = lines.index(f"var calc{start}:u64 = 0")
    return lines[i:lines.index(f"var calc{stop}:u64 = 0",i+1)]


def released(project,tag,lines):
    # The generated price, gain, margin and cap calculations are shared.
    # Their exact financial interpretation is unnecessary here. Allow
    # every word at each boundary, even incompatible combinations.
    first = [s.replace("look_","") for s in lines[47:627]]
    second = lines.index("let calc1:u64 = load8(portfolio, base + 1)")
    require(first==lines[second:second+len(first)],"different settlement between visits")
    for line in ("let calc5:u64 = load64(portfolio, base + 88)",
                 "let calc32:u64 = market.pool","let calc33:u64 = market.insurance",
                 "let calc35:u64 = market.lent"):
        require(line in first,"settlement read "+line)

    pool,cross,lent,lock,loss,gain,gains,live,margin,cap = z.Ints(
        "pool cross lent lock loss gain gains live margin cap")
    inputs = {32:pool,33:cross,35:lent,5:lock,65:loss,71:gain,78:gains,
              23:live,109:margin,134:cap}
    code = (section(first,72,77)+section(first,79,89)+section(first,127,129)
            +section(first,135,160))
    p = Fragment(code,inputs)
    require(not p.flags and not p.stale,"unexpected settlement cuts")
    success = z.And(words(*inputs.values()),p.ok)
    unlocked = p[85]-p[128]
    paid = p[156]
    prove("loss paid by existing lock "+str(tag),success,z.And(
        p[76]+p[85]==lock,p[81]+p[83]==pool+cross+p[76],
        p[88]+p[76]==p[74],p[128]==least(p[85],margin)))
    prove("settlement accounts and released money "+str(tag),success,z.And(
        words(unlocked),p[157]+p[154]+paid==p[81]+p[83],
        p[157]+p[154]+p[128]+unlocked+paid==pool+cross+lock))

    # Read the carry from the first pass, including the saturating debt
    # counter. Its additions must succeed before the second pass starts.
    a,b,kept,credit,due,left = z.Ints("free debt kept credit due left")
    look = Fragment([s.replace("look_","") for s in lines[621:655]],
                    {85:left,128:kept,156:credit,88:due,"free":a,"debt":b})
    total = a+(left-kept)+credit
    valid = z.And(words(a,b,kept,credit,due,left),kept<=left)
    prove("released money and capped debt "+str(tag),valid,z.And(
        look.ok==(total<=MAX),z.Implies(look.ok,z.And(
            look.env["next_a"]==total,look.env["next_b"]==least(MAX,b+due)))))
    return observe(project,tag,"release",success,
        dict(used=p[76],repaid=p[80],paid=paid,advance=p[153],unlocked=unlocked),
        dict(pool=pool,cross=cross,locked=lock),dict(pool=p[157],cross=p[154],locked=p[128]))


def payment(project,tag,lines):
    due,kept,margin,pool,cross,lent,free,spare = z.Ints(
        "due kept margin pool cross lent free spare")
    # CloseBroken uses its spare register for a close count, with a
    # literal zero at the top-up site. Refresh uses the cash surplus.
    usable = spare if tag==10 else ZERO
    params = {88:due,128:kept,109:margin,154:cross,157:pool,158:lent,
              "free":free,"spare":usable}
    p = Fragment(section(lines,166,183),params)
    require(not p.flags and not p.stale,"payment flags")
    dom = z.And(words(*params.values()),kept<=margin,p.ok)
    amount = least(free,due)
    fill = least(usable,margin-kept)
    prove("debt payment and lock top-up "+str(tag),dom,z.And(
        p[167]==amount,p[174]==free-amount,p[175]==due-amount,p[180]==fill,
        p[181]==usable-fill,p[182]==kept+fill,p[170]+p[172]==pool+cross+amount))
    if tag==10:
        i = lines.index("var calc183:u64 = 0")
        j = lines.index("let next_a:u64 = calc174",i)
        require(lines[j:j+8]==["let next_a:u64 = calc174","let next_c:u64 = calc181",
                "market.pool = calc172","market.insurance = calc170","market.gains = calc155",
                "market.lent = calc173","if calc189 == 1","for calc190 in 0..12"] and
                "store64(tail(portfolio), offset + 88, calc182)" in lines,
                "refresh post-settlement writes")
        side,units,unpaid = z.Ints("side units unpaid")
        erase = Fragment(lines[i:j],{1:side,2:units,159:unpaid,182:p[182]})
        ok = z.And(dom,words(side,units,unpaid))
        prove("refresh erase flags",ok,z.And(*erase.flags))
        prove("refresh clearing preserves the lock column",ok,z.And(
              erase.ok,z.Implies(erase[189]==1,p[182]==0)))
    return observe(project,tag,"payment",dom,
        dict(payment=amount,repaid=p[169],filled=fill),
        dict(pool=pool,cross=cross,locked=kept,available=free,spare=usable),
        dict(pool=p[172],cross=p[170],locked=p[182],available=p[174],spare=p[181]))


def close(project,lines):
    start,dest = writes(lines)
    # Quantify over both choices to close or retain the leg. The solvency
    # test and the reason for an attempted close are irrelevant to cash.
    # The conversion at 248 is also arbitrary on successful executions.
    params = {n:z.Int("close_"+str(n)) for n in
              (1,2,7,11,12,13,18,25,28,31,37,39,40,41,109,126,159,170,172,173,
               174,175,182,215,248,"spare","walk_slot")}
    params[23] = z.If(params[7]==0,1,0)
    p = Fragment(lines[1466:1609]+lines[1623:start],params)
    domain = z.And(words(*params.values()),params[215]<=1)
    require(len(p.stale)==1,"expected close freshness check")
    prove("close branch flag operands",domain,z.And(*p.flags))
    success = z.And(domain,p.ok,*p.stale)
    pool,cross,buffer,lock = (params[k] for k in (172,170,40,182))
    a,b,c = (p[dest[k]] for k in ("pool","insurance","buffer"))
    kept = z.If(p[dest["clear"]]==1,0,p[dest["lock"]])
    prove("closure redistributes only between the pots and lock",success,z.And(
        a+b+c+kept==pool+cross+buffer+lock,p.env["next_a"]==params[174],
        a>=pool,b>=cross,kept<=lock))
    return observe(project,12,"close",success,
        dict(surrendered=lock-kept,payment=a-pool+b-cross,repaid=b-cross),
        dict(pool=pool,cross=cross,buffer=buffer,locked=lock),
        dict(pool=a,cross=b,buffer=c,locked=kept))


def composition():
    # Compose the three scalar identities for one visited position. Market
    # sums include untouched rewards and may exceed a single word.
    m0,m1,m2,m3 = z.Ints("market_before market_settled market_paid market_after")
    l0,l1,l2,l3 = z.Ints("lock_before lock_settled lock_filled lock_after")
    gain,unlock,used,paid,fill,forfeit = z.Ints("gain unlock used paid fill forfeit")
    # Refresh can only fill. CloseBroken can only forfeit.
    dom = z.And(m0>=0,m1>=0,m2>=0,m3>=0,
                words(l0,l1,l2,l3,gain,unlock,used,paid,fill,forfeit),
                m1+gain==m0+used,l1+unlock+used==l0,
                m2==m1+paid,l2==l1+fill,m3==m2+forfeit,l3+forfeit==l2,
                z.Or(forfeit==0,fill==0))
    spent = used+forfeit
    prove("one market plus its position",dom,z.And(
          spent+unlock<=l0,l3+unlock+spent==l0+fill,m3+gain==m0+spent+paid,
          m3+l3+unlock+gain==m0+l0+paid+fill))

    # Prefix identity for the generated two passes. In particular the
    # amount paid is limited by free, even for a saturated debt on 12.
    available,prior,next_due = z.Ints("available prior next_due")
    step = least(available-least(available,prior),next_due)
    prove("natural debt and amount paid over an additional visit",
          z.And(words(available,next_due),prior>=0),z.And(
              least(least(prior,MAX)+next_due,MAX)==least(prior+next_due,MAX),
              least(available,prior)+step==least(available,prior+next_due)))


def whole(project,tag,guards,tail):
    closing = tag==12
    valid,admitted,allowed,free,total = walk.decision(tag,guards,count_closes=closing)
    prove("walk cash decision "+str(tag),valid,admitted==allowed)
    paid = least(free,total)
    surplus = ZERO if closing else free-least(total,MAX)
    prove("cash remaining for top-ups "+str(tag),z.And(valid,admitted),
          z.And(surplus==free-paid,words(surplus)))

    # The reduction actually reads eight lock cells at offset 224 + i*96.
    # Index the row identities in physical order. Sums are unchanged by
    # market visit order. Pad unused slots with zero contributions.
    output = {}
    rows,ok,_,same = walk.terminal(tail,count_closes=closing,outputs=output)
    prove("cash terminal stores "+str(tag),z.And(rows,ok),same)
    old = z.IntVector("old_lock",8)
    new = z.IntVector("column_224",8)
    gains = z.IntVector("row_gains",8)
    unlocked = z.IntVector("row_unlocked",8)
    spent = z.IntVector("row_spent",8)
    incoming = z.IntVector("row_payment",8)
    filled = z.IntVector("row_fill",8)
    dues = z.IntVector("row_due",8)
    before = z.IntVector("market_before",8)
    after = z.IntVector("market_after",8)
    initial,header = z.Ints("initial_capital old_header_locked")
    steps = []
    for i in range(8):
        steps.append(z.And(before[i]>=0,after[i]>=0,incoming[i]<=dues[i],
                     spent[i]+unlocked[i]<=old[i],
                     new[i]+spent[i]+unlocked[i]==old[i]+filled[i],
                     after[i]+gains[i]==before[i]+spent[i]+incoming[i]))
    # On 12 the carried spare is a count of closures and the terminal
    # capital store is the literal zero. On 10 it is the unspent surplus.
    remaining = surplus-z.Sum(filled)
    domain = z.And(rows,ok,valid,admitted,*steps,
          words(initial,header,*old,*gains,*unlocked,*spent,*incoming,*filled,*dues),
          header==z.Sum(old),free==initial+z.Sum(gains)+z.Sum(unlocked),
          total==z.Sum(dues),z.Sum(incoming)==paid,remaining>=0,
          z.Sum(filled)==0 if closing else z.Int("spare")==remaining)
    prove("owedByAll internal redistribution "+str(tag),domain,
          initial+header+z.Sum(before)==output["capital"]+output["locked"]+z.Sum(after))
    key = z.Int("portfolio_key")
    return observations(project,"walk_cash_portfolio",3,
        {"balances.key":key,"balances.capital":initial,"balances.locked":header,
         "spent":z.Sum(spent),"unlocked":z.Sum(unlocked),"gains":z.Sum(gains),
         "paid":paid,"filled":z.Sum(filled)},
        {"balances.capital":output["capital"],"balances.locked":output["locked"]},
        None,z.And(domain,key>=0,key<2**256),"RecordsFollowTheVault portfolio "+str(tag))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER,"cash build")
    contracts = []
    composition()
    walk.lookup()
    for tag,digest in PINS.items():
        k = str(tag)
        frame = history["selectors"][k]
        row = rows[k]
        raw = (project/row["output"]).read_bytes()
        require(row["generated"] and not row["linked_only"] and
                sha256(raw).hexdigest()==digest==row["source_sha256"]==
                frame["source_sha256"]==build["bindings"][k]["source"],"cash source "+k)
        require(frame["external_calls"]==0 and not frame["closed"] and
                not frame["created_token_vaults"] and not frame["dex_write_ranges"] and
                all(lo>=408 or hi<=400 for _,lo,hi in frame["market_write_ranges"]) and
                all(role=="portfolio" for role,_,_ in frame["portfolio_write_ranges"]),
                "vault, DEX and rewards frame "+k)
        source = raw.decode("ascii")
        guards,tail = walk.parse(source,tag,count_closes=(tag==12))
        lines = [""]+[s.strip() for s in source.splitlines()]
        _,fields = walk.layout(lines[6],"account books remaining group 253 market owned ")
        for name,offset in (("pool",360),("insurance",368),("lent",384),("buffer",392)):
            require(fields[name]==(offset,8),"market layout "+name)
        contracts.extend([released(project,tag,lines),payment(project,tag,lines)])
        if tag==12:
            contracts.append(close(project,lines))
        contracts.append(whole(project,tag,guards,tail))

    return dict(target="Never.RecordsFollowTheVault / Portfolio 10 and 12",scope=__doc__,
                source_sha256={str(k):v for k,v in PINS.items()},contracts=contracts,
                assumptions=["Successful checked walks and ordered, non-aliasing same-DEX markets",
                             "Each occupied row visited once with stable reads and clock on both passes",
                             "Initial locked header sums the eight rows, empty rows have zero locks",
                             "Identical deterministic callback values at price, gain, cap and margin cuts",
                             "Successful contract conversions, decoded layout and isolated account stores"],
                limitations=["Local equality for these selectors and unchanged vault",
                             "No proof of price or admission semantics, history or linked execution"],
                formal_equivalence=False)
