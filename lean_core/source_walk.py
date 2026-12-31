"""Source contracts for generated PassedWalk control and accounting.

The loader supplies distinct fixed roles and an ordered, non-aliasing
group with stable account identity on both visits. Assume the clock and
declared ABI, and successful callback arithmetic. Per position the first
callback returns checked free + released and capped debt + due. The second
recomputes the same due, pays up to free and fills locks up to spare.
Callback formulas, their outputs and conditions for success are assumptions.
Verify the surrounding control, state wiring, write frame and final reduction,
not the compiler, ELF, callback internals, runtime or global protocol.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from backing_invariants import MAX, least, words, prove, require


def match(pattern, text):
    m = re.fullmatch(pattern,text)
    require(m,"unsupported source: "+text[:180])
    return m


def sat(label,*facts):
    s=z.SolverFor("QF_LIA")
    s.set(timeout=10000)
    s.add(*facts)
    require(s.check()==z.sat,"missing witness "+label)
    print(label)


def layout(line, prefix):
    require(line.startswith(prefix),prefix)
    at=0
    offsets={}
    for field in line[len(prefix):].split():
        name,t=field.split(":")
        require(name not in offsets,"duplicate field")
        w=int(t[6:]) if t.startswith("opaque") else 32 if t=="pubkey" else int(t[1:])//8
        offsets[name]=(at,w)
        at+=w
    return at,offsets


def visit(lines,reading,tag):
    # Normalize the first loop's alpha-renamed local variables.
    if reading:
        lines=[re.sub(r"\blook_","",s) for s in lines]
    head="""require market.lamports != 0 else 31
require market.magic == 1347701581 else 100
require market.dex == exchange.key else 32
require market.mid > previous else 110
previous = market.mid
var place:u64 = 8
for i in 0..8
if place == 8
if load8(portfolio, 136 + i * 96) != 0
if load64(portfolio, 144 + i * 96) == market.mid
place = i
end
end
end
done
require place < 8 else 125
let offset:u64 = place * 96
let base:u64 = 136 + offset
require key_matches(portfolio, base + 16, market) == 1 else 110""".splitlines()
    require(lines[:len(head)]==head,"ordered lookup and key binding")
    second="debt = next_b" if reading else "spare = next_c"
    require(lines[-2:]==["free = next_a",second],"state handoff")
    body=lines[len(head):-2]
    split=next(i for i,s in enumerate(body) if s.startswith("let next_"))
    depth=0
    for s in body[:split]:
        # Reject early exits, nested iterations, account writes, writes to
        # carried state and any non-scalar side effects inside the callbacks.
        match(r"(?:(?:var|let) calc\d+:u(?:64|128) = .+|calc\d+ = .+|require .+ else \d+|if .+|else|end)",s)
        require(not re.search(r"\b(?:store\w*|invoke|close|log\w*)\(",s),s)
        if s.startswith("if "):
            depth+=1
        elif s in ("else","end"):
            require(depth>0,s)
            depth-=int(s=="end")
    require(depth==0,"conditional handoff")
    for i,key in enumerate("ab" if reading else "ac"):
        match(fr"let next_{key}:u64 = calc\d+",body[split+i])
    effects=body[split+2:]
    if reading:
        require(not effects,"first pass must be read-only")
        return
    fields=["pool","insurance","gains","lent"]
    if tag==12:
        fields+=["status","wind_down_slot","buffer","legs"]
    for name in fields:
        match(fr"market\.{name} = "+(r"u8\(calc\d+\)" if name=="status" else r"calc\d+"),effects.pop(0))
    if tag==12:
        match(r"if calc\d+ == 1",effects.pop(0))
        for own,other in (("long","short"),("short","long")):
            for name in (own+"_oi",own+"_raw",other+"_oi"):
                match(fr"market\.{name} = calc\d+",effects.pop(0))
            require(effects.pop(0)==("else" if own=="long" else "end"),"side write")
    match(r"if calc\d+ == 1",effects[0])
    counter=match(r"for (calc\d+) in 0\.\.12",effects[1])[1]
    require(effects[2:5]==[f"store64(tail(portfolio), offset + {counter} * 8, 0)","done","else"]
            and len(effects)==11 and effects[-1]=="end","whole-row clear")
    for at,s in zip(range(56,96,8),effects[5:-1],strict=True):
        match(fr"store64\(tail\(portfolio\), offset \+ {at}, calc\d+\)",s)


def parse(source,tag,*,count_closes=False):
    raw=source.splitlines()
    lines=[s.strip() for s in raw]
    require(lines[1:3]==["checked integers","input tag:u8"],"header")
    size,fields=layout(lines[4],"account portfolio mut owned prefix ")
    require(size==136 and all(fields[n]==(at,8) for n,at in
            zip(("capital","locked","mm","im"),range(104,136,8))),"portfolio layout")
    size,market=layout(lines[5],"account books remaining group 253 market owned ")
    require(size==472 and market["mid"]==(8,8) and market["dex"]==(16,32),"group layout")
    first=raw.index("for look_j in 0..len(books)")
    stop=raw.index("done",first)
    second=raw.index("for j in 0..len(books)",stop+1)
    end=raw.index("done",second)
    prefix=f"""require exchange.lamports != 0 else 31
require exchange.magic == 1480934480 else 100
require portfolio.lamports != 0 else 31
require data_len(portfolio) == 904 else 32
require portfolio.magic == 1330398800 else 100
require tag == {tag} else 30
require portfolio.exchange == exchange.key else 127
let most:u64 = {MAX}
var active:u64 = 0
for h in 0..8
if load8(portfolio, 136 + h * 96) != 0
active = active + 1
end
done
require len(books) == active else 122
var previous:u64 = 0
var free:u64 = portfolio.capital
var debt:u64 = 0
var spare:u64 = 0
var walk_slot:u64 = clock_slot()""".splitlines()
    require(lines[6:first]==prefix,"entry or initial state")
    visit(lines[first+1:stop],True,tag)
    visit(lines[second+1:end],False,tag)
    middle=lines[stop+1:second]
    if count_closes:
        require(tag==12 and fields["bankrupt"]==(4,4) and fields["exchange"]==(8,32)
                and fields["roles"]==(40,64),"close header layout")
        require(middle[-2:]==["spare = 0","previous = 0"],"initial close count and market order")
        return middle[:-2],lines[end+1:]
    require(middle[-5:]==["spare = 0","if free >= debt","spare = free - debt","end",
                          "previous = 0"],"decision output or pass order")
    return middle[:-5],lines[end+1:]


def lookup():
    # First match by id, then check its key. Earlier steps may clear
    # only rows with a smaller id. The surviving rows retain their id,
    # active byte and key because all partial stores start at byte 56.
    ids=z.IntVector("row_id",8)
    active=[z.Bool(f"active_{i}") for i in range(8)]
    cleared=[z.Bool(f"cleared_{i}") for i in range(8)]
    current=z.Int("current_id")
    domain=z.And(words(current,*ids),current>0,
                 *(z.Implies(c,mid<current) for c,mid in zip(cleared,ids)))
    first=second=z.IntVal(8)
    hits=[]
    for i,mid in enumerate(ids):
        hit=z.And(active[i],mid==current)
        hits.append(hit)
        first=z.If(z.And(first==8,hit),i,first)
        second=z.If(z.And(second==8,z.Not(cleared[i]),hit),i,second)
    prove("ordered visits preserve first matching row",domain,
          z.And(first==second,(first<8)==z.Or(*hits),
                *(z.Implies(first==i,z.And(hit,*(z.Not(x) for x in hits[:i])))
                  for i,hit in enumerate(hits))))
    # A strictly increasing list picks distinct slots. With the checked
    # account count, no active position can have been omitted.
    seen=[z.Bool(f"selected_{i}") for i in range(8)]
    prove("distinct matches cover every active slot",
          z.And(*(z.Implies(s,a) for s,a in zip(seen,active)),
                z.Sum([z.If(s,1,0) for s in seen])==z.Sum([z.If(a,1,0) for a in active])),
          z.And(*(s==a for s,a in zip(seen,active))))


def excess(a,b):
    return z.If(a>b,a-b,0)


def accounting():
    # Induction on a prefix of successful callbacks. Total debt has no
    # word bound. Admitting a capped MAX debt as fully paid is forbidden.
    cap,released,due,gain,new=z.Ints("capital released due gain new_due")
    free=cap+released
    debt=least(due,MAX)
    premise=z.And(words(cap,released,gain,new),free+gain<=MAX,due>=0)
    prove("look state after each additional position",premise,
          z.And(free+gain==cap+(released+gain),least(debt+new,MAX)==least(due+new,MAX)))
    total,filled,need=z.Ints("total_debt prior_locks need")
    left=excess(cap,due)
    spare=excess(excess(cap,total),filled)
    premise=z.And(words(cap,new,filled,need),0<=due,due+new<=total)
    prove("step pays debt and then tops up the lock from spare",premise,
          z.And(left-least(left,new)==excess(cap,due+new),
                spare-least(spare,need)==excess(excess(cap,total),filled+need),
                spare<=left-least(left,new)))


def decision(tag,guards,*,count_closes=False):
    free,total=z.Ints("free total")
    debt=least(total,MAX)
    env={"free":free,"debt":debt,"most":MAX}
    checks=[]
    for line in guards:
        m=match(r"require (\w+) (<|>=|<=|>) (\w+) else \d+",line)
        a,b=env[m[1]],env[m[3]]
        checks.append({"<":a<b,">=":a>=b,"<=":a<=b,">":a>b}[m[2]])
    if count_closes:
        require(tag==12,"close count requires liquidation")
        allowed=free<=total
    else:
        allowed=z.And(total<=free,total<MAX) if tag==10 else free<debt
    return z.And(words(free),total>=0),z.And(*checks),allowed,free,total


def terminal(lines,*,count_closes=False,outputs=None):
    if count_closes:
        require(lines[17:21]==["if spare != 0","portfolio.bankrupt = 1","end","portfolio.capital = 0"],
                "conditional bankruptcy marker and zero capital")
        lines=lines[:17]+lines[20:]
    require(lines[:6]==["var locks:u64 = 0","var margins:u64 = 0","var initials:u64 = 0",
                        "for x in 0..8","let pos:u64 = x * 96","if is_zero(portfolio, 208 + pos, 24) == 0"]
            and lines[15:17]==["end","done"] and len(lines)==22 and lines[-1]=="accept","reduction bounds")
    names=["locks","margins","initials"]
    cells={n:z.IntVector("column_"+str(n),8) for n in (208,216,224)}
    domain=z.And(*(words(*xs) for xs in cells.values()))
    reads={}
    for line in lines[6:9]:
        m=match(r"let (\w+):u64 = load64\(portfolio, (\d+) \+ pos\)",line)
        reads[m[1]]=int(m[2])
    sums={n:z.IntVal(0) for n in names}
    checks=[]
    for i in range(8):
        # A skipped 24-byte span contains three zeros. Unconditional
        # addition gives the very same sums and cannot fail on those rows.
        values={n:cells[at][i] for n,at in reads.items()}
        for line in lines[9:12]:
            m=match(r"require (\w+) <= most - (\w+) else 34",line)
            checks.append(sums[m[1]]<=MAX-values[m[2]])
        for line in lines[12:15]:
            m=match(r"(\w+) = (\w+) \+ (\w+)",line)
            sums[m[1]]=sums[m[2]]+values[m[3]]
            checks.append(sums[m[1]]<=MAX)
    spare=z.Int("spare")
    if count_closes:
        sums["0"]=z.IntVal(0)
    else:
        sums["spare"]=spare
    stores={}
    for line in lines[17:21]:
        m=match(r"portfolio\.(\w+) = (\w+)",line)
        stores[m[1]]=sums[m[2]]
    expected={"capital":0 if count_closes else spare,"locked":z.Sum(cells[224]),"mm":z.Sum(cells[208]),"im":z.Sum(cells[216])}
    require(stores.keys()==expected.keys(),"terminal write frame")
    fits=words(*expected.values())
    same=z.And(*(stores[n]==v for n,v in expected.items()))
    if outputs is not None:
        outputs.update(stores)
    return z.And(domain,words(spare)),z.And(*checks),fits,same


def verify(source,tag):
    from rb import ir
    require(ir.encode_typed(source)[0],"missing typed source")
    guards,tail=parse(source,tag)
    name=f"Walk {tag} "
    domain,ok,allowed,free,total=decision(tag,guards)
    spare=z.If(free>=least(total,MAX),free-least(total,MAX),0)
    prove(name+"capped-debt decision",domain,ok==allowed)
    prove(name+"decision seeds spendable balance",z.And(domain,ok),
          spare==(excess(free,total) if tag==10 else 0))
    rows,valid,representable,same=terminal(tail)
    prove(name+"terminal sums fit iff every addition succeeds",rows,valid==representable)
    prove(name+"terminal capital and totals",z.And(rows,valid),same)
    sat(name+"WITNESS nonempty accepted accounting",domain,ok,free==12,total==(8 if tag==10 else 16),
        rows,valid,same,z.Int("spare")==spare,z.IntVector("column_224",8)[1]==1)
    sat(name+"WITNESS unrepresentable sum",rows,z.Not(valid))
    sat(name+"WITNESS saturated tie refused",domain,z.Not(ok),free==MAX,total==MAX+1)
    # Exact boundary mutations must have a counterexample, not just a parse error.
    before,after=(("debt < most","debt <= most") if tag==10 else ("free < debt","free <= debt"))
    require(source.count(before)==1,before)
    altered,_=parse(source.replace(before,after),tag)
    _,mutant,_,_,_=decision(tag,altered)
    sat(name+"MUTATION REJECTED "+after,domain,mutant,z.Not(allowed))
    _,changed=parse(source.replace("portfolio.locked = locks","portfolio.locked = margins"),tag)
    rows,valid,_,same=terminal(changed)
    sat(name+"MUTATION REJECTED wrong aggregate",rows,valid,z.Not(same))
    for old,new in [("debt = look_next_b","debt = look_next_a"),
                    ("spare = next_c","spare = next_a"),
                    ("offset + 88,","offset + 80,"),
                    ("previous = 0\nfor j","previous = 1\nfor j"),
                    ("    free = look_next_a","    market.pool = 0\n    free = look_next_a")]:
        require(source.count(old)==1,old)
        try:
            parse(source.replace(old,new),tag)
        except AssertionError:
            print(name+"STRUCTURAL MUTATION REJECTED",old)
        else:
            raise AssertionError("undetected change "+old)


if __name__=="__main__":
    compiler=Path(os.environ.get("ROOTBIT_HOME",HERE.parents[1]/"rootbit")).resolve()
    sys.path.insert(0,str(compiler))
    import rb
    require(compiler in Path(rb.__file__).resolve().parents,"compiler")
    project=Path(sys.argv[1]).resolve()
    entries=json.loads((project/"inventory.json").read_text())["selectors"]
    lookup()
    accounting()
    for tag in (10,12):
        entry=entries[str(tag)]
        path=(project/entry["output"]).resolve()
        require(entry["generated"] and path.parent==project,"generated Walk")
        raw=path.read_bytes()
        require(sha256(raw).hexdigest()==entry["source_sha256"],"Walk source digest")
        print("Generated Walk",tag,entry["source_sha256"],flush=True)
        verify(raw.decode("utf8"),tag)
