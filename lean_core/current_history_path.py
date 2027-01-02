"""Changing writers in Sane and NoRugText on decoded Core entries.

Fix a finite set containing the queried keys and the writers. It need
not exhaust the market or its backing. The unselected remainder may
contain both additional holders and excess coverage. A completed entry
does not choose the next writer set. Split every cell by BOTH writer
sets and one fixed selection. This permits arbitrary overlap on an
unbounded sequence, including the empty set and newly created accounts.

Use the source-checked projections for changes to raw units, unpaid
amounts, counts and the vault, the frame outside each write, and the
StillLive / NotSmaller / AsksAtLeast premises of the respective tallies.
Vault coverage has the same OnlyItSigns premise as the source checks.
"""
import json
from hashlib import sha256

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_backed import sub
from current_core import TAGS
from current_exit_history import Native, Z
from current_no_rug import relation
from current_sane_history import BUFFER, GAINS, KEEPS, LOCK, STAYS
from current_trading import observe


def step(native,limit,total,selected,a,b,x,y,new):
    return native("history_members",Z,
        dict(removed=a,added=b,pick_old=x,pick_new=y,next_limit=new),
        dict(limit=limit,total=total,selected=selected))


def bind(project,native):
    a,b,x,y,watch,rest,old,new = z.Ints("a b x y watch rest old new")
    total = a+watch+rest
    selected = x+watch
    # A successful delta need not be balanced. E.g. a credit received
    # from a different DEX increases the unrecorded surplus.
    d = z.And(words(old,new),watch>=0,rest>=0,x>=0,y>=0,x<=a,y<=b,
              total<=old,old+b<=new+a)
    spec = observe(project,"history_members",5,
        dict(removed=a,added=b,pick_old=x,pick_new=y,next_limit=new),
        dict(limit=old,total=total,selected=selected),
        dict(limit=new,total=b+watch+rest,selected=y+watch),d,
        "Distinct watched and unwatched keys")
    native.checked[spec["file"]] = "history_path",spec["sha256"]
    return spec


def partition(native):
    # Multiplicities are zero or one. A distinct key contributes to
    # exactly one of eight disjoint sums. No assumption that an incoming
    # writer is different from the last entry's writers.
    cells = [(i,j,k) for i in range(2) for j in range(2) for k in range(2)]
    a,b,c = z.Bools("written written_next watched")
    amount = z.Int("value")
    def fold(v,i=None,j=None,k=None):
        return sum((n for (p,q,r),n in v.items()
                 if i in (None,p) and j in (None,q) and k in (None,r)),Z)
    empty = dict.fromkeys(cells,Z)
    def view(p):
        return {key:z.FreshInt(p) for key in cells}
    def nonnegative(v):
        return z.And(*(x>=0 for x in v.values()))
    head = {t:z.If(z.And(a==bool(t[0]),b==bool(t[1]),c==bool(t[2])),amount,Z)
            for t in cells}
    before,first,last = view("before"),view("first"),view("last")
    cons = {t:before[t]+head[t] for t in cells}
    prove("HistoryPath partition cons",z.And(amount>=0,nonnegative(before)),
        z.And(nonnegative(cons),fold(cons)==fold(before)+amount,
              fold(cons,k=1)==fold(before,k=1)+z.If(c,amount,0),
              fold(cons,i=1)==fold(before,i=1)+z.If(a,amount,0),
              fold(cons,j=1)==fold(before,j=1)+z.If(b,amount,0)))
    r = step(native,Z,fold(empty),fold(empty,k=1),Z,Z,Z,Z,Z)
    prove("HistoryPath no records",z.BoolVal(True),
          z.And(r.admit,r.selected==0,r.total==0,r.limit==0))
    mid = {t:first[t] if t[0] else before[t] for t in cells}
    end = {t:last[t] if t[1] else mid[t] for t in cells}
    l,m,n = z.Ints("initial_bound middle_bound final_bound")
    d = z.And(nonnegative(before),nonnegative(first),nonnegative(last),
              words(l,m,n),fold(before)<=l,
              l+fold(mid,i=1)<=m+fold(before,i=1),
              m+fold(end,j=1)<=n+fold(mid,j=1))
    u = step(native,l,fold(before),fold(before,k=1),
        fold(before,i=1),fold(mid,i=1),fold(before,i=1,k=1),fold(mid,i=1,k=1),m)
    v = step(native,u.limit,u.total,u.selected,
        fold(mid,j=1),fold(end,j=1),fold(mid,j=1,k=1),fold(end,j=1,k=1),n)
    def matches(r,data,bound):
        return z.And(r.admit,r.limit==bound,r.selected==fold(data,k=1),
                     r.total==fold(data),r.selected<=r.total,r.total<=r.limit)
    prove("HistoryPath entry and next writer partition",d,z.And(
          matches(u,mid,m),matches(v,end,n),
          v.limit-v.total>=l-fold(before)),timeout_ms=60_000)


def changes(project,native,refs):
    # Apply the native transport to each output delta. The outside
    # summands are arbitrary and the prior balance is a pre-state fact.
    cases = []
    def apply(label,domain,l,m,a,b,x=None,y=None):
        w,h = z.FreshInt("other_selected"),z.FreshInt("unselected")
        total = a+w+h
        base = z.And(domain,w>=0,h>=0,total<=l)
        if x is None:
            x,y = z.FreshInt("included_old"),z.FreshInt("included_new")
            base = z.And(base,0<=x,x<=a,0<=y,y<=b)
        u = step(native,l,total,x+w,a,b,x,y,m)
        prove("HistoryPath "+label,base,z.And(
            u.admit,u.limit==m,u.total==w+h+b,u.selected==w+y,
            u.selected<=u.total,u.total<=u.limit,
            u.limit-u.total>=l-total),timeout_ms=60_000)
        cases.append(label)
    t,u,d = relation(project,"count_trade",refs)
    for field in ("long","short","count"):
        p,q = "market_"+field,"pair_"+field
        apply("pair "+field,d,t["balances."+p],u[p],t["balances."+q],u[q])
    t,u,d = relation(project,"count_market",refs)
    pick = z.Bool("chosen")
    for p,side in (("long_raw",1),("short_raw",2),("legs",0)):
        def amount(s,n):
            return z.If(s==side,n,0) if side else z.If(s==0,0,1)
        a = amount(t["balances.side"],t["balances.units"])
        b = amount(u["side"],u["units"])
        apply("single "+p,d,t["balances."+p],u[p],a,b,z.If(pick,a,0),z.If(pick,b,0))
    t,u,d = relation(project,"sane_holdings",refs)
    apply("gain",d,t["balances.total"],u["total"],t["balances.part"],u["part"])
    t,u,d = relation(project,"vault_record",refs)
    fields = ("capital","locked","pool","cross","rewards","buffer")
    a = sum(t["balances."+k] for k in fields)
    b = sum(u[k] for k in fields)
    apply("vault movement",d,t["balances.vault"],u["vault"],a,b,
          z.If(pick,a,0),z.If(pick,b,0))
    vault,credit,recorded = z.Ints("vault credit recorded")
    apply("redistribution",words(vault,recorded),vault,vault,recorded,recorded)
    apply("frame or outside credit",z.And(words(vault,credit),vault+credit<=MAX),
          vault,vault+credit,Z,Z,Z,Z)
    return cases


def single(project,native,refs):
    # One booking and payment in a walk. Match bookedBy to the
    # pre-payment claim as in current_booked.walk. Incoming coverage
    # belongs to *all* writers, even when this one is not watched.
    a,b,book = relation(project,"booked_position",refs)
    x,y,pay = relation(project,"gain_funds",refs)
    prior = a["balances.prior"]
    after = a["balances.unpaid"]
    claim = x["claim"]
    limit,w,r,f,g = z.Ints("old_debt watched_else elsewhere funds_before funds_after")
    pick = z.Bool("selected_writer")
    def take(value):
        return z.If(pick,value,0)
    d = z.And(book,pay,words(limit),w>=0,r>=0,prior+w+r<=limit,
        claim==b["booked"],after==claim-x["paid"],
        x["balances.outstanding"]==limit-prior+claim,
        f>=0,f<=x["balances.funds"],g>=y["funds"])
    start = take(prior)+w
    u = step(native,limit,prior+w+r,start,prior,claim,
             take(prior),take(claim),x["balances.outstanding"])
    v = step(native,u.limit,u.total,u.selected,claim,after,
             take(claim),take(after),y["outstanding"])
    charge = take(b["paid"]+b["lost"])
    old,new = least(f,start),least(g,v.selected)
    post = z.And(u.admit,v.admit,v.limit==y["outstanding"],
        v.selected==take(after)+w,v.total==after+w+r,v.total<=v.limit,
        words(old,new,charge),old<=new+charge)
    prove(GAINS+" one writer before and after payment",d,post,timeout_ms=60_000)
    # Tallied.entry can be preceded by an arbitrary prefix, and
    # followed by any valid suffix. Both use unbounded natural sums.
    n,m,first,last = z.Ints("prefix suffix initial final")
    ticket = native("booked_tally",Z,dict(initial=first,charge=charge),
        dict(spent=least(n,MAX),remaining=sub(first,n)))
    join = z.And(d,post,words(first,last),n>=0,m>=0,first<=old+n,new<=last+m)
    prove(GAINS+" one writer entry in Tallied",join,z.And(
        ticket.admit,ticket.spent==least(n+charge,MAX),
        ticket.remaining==sub(first,n+charge),ticket.remaining<=new,
        first<=last+n+charge+m),timeout_ms=60_000)


def verify(project,history):
    native = Native(project,history)
    hashes = {str(t):history["selectors"][str(t)]["source_sha256"] for t in TAGS}
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    for key,digest in hashes.items():
        data = (project/inventory[key]["output"]).read_bytes()
        require(sha256(data).hexdigest()==digest,"changed history writer "+key)
    bound = {}
    for name in ("reached","sane_history","booked"):
        report = json.loads((project/("current-"+name+".json")).read_bytes())
        if name!="booked":
            require(report["source_sha256"]==hashes,"changed history inputs "+name)
            bound.update(report["relations"])
        for item in report["contracts"]:
            require(item["verification"]["status"]=="proved" and
                    item["verification"]["accepting_paths"],"unproved "+item["file"])
            native.checked[item["file"]] = name,item["sha256"]
    spec = bind(project,native)
    from current_history_terms import instantiate
    source_rules = instantiate(project,native)
    partition(native)
    refs = {}
    cases = changes(project,native,refs)
    single(project,native,refs)
    require(refs.items()<=bound.items(),"missing history projection "+str(refs.items()-bound.items()))
    return dict(contracts=[spec],targets=[KEEPS,STAYS,GAINS,LOCK,BUFFER],scope=__doc__,
        source_sha256=hashes,relations=refs,uses=native.used,transitions=cases,
        source_rules=source_rules,
        formal_equivalence=False,history_proved=False)
