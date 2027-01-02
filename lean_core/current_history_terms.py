"""Specialize history constructors at the source observation itself.

For each relation R, prove R(a,b) and the prefix invariant imply both
admission and preservation by the next native program. Reconstruct
R at the decoded operation's inputs and outputs, checking AST identity up to equality symmetry
against the verified observation. Apply the same substitution to the
entire implication. An independent existential choice of post-state,
a successful example or a digest match alone cannot supply this cut.
"""
from collections import defaultdict
import z3 as z
from rb import ir
from rb.language import Program
from rb.verify import paths

from backing_invariants import MAX, least, prove, require
from current_backed import sub
from current_exit_history import Z, val
from rootbit_observations import HISTORY


def branch(project,name,a,b):
    p = Program(ir.encode((project/(name+".root")).read_text()))
    choices = []
    for s in paths(p):
        mapping = [(s.initial[k],v) for k,v in a.items()]
        guard = z.substitute(z.And(*s.conditions),*mapping)
        out = z.And(*(z.substitute(s.env[k],*mapping)==v for k,v in b.items()))
        choices.append(z.And(guard,out))
    return z.Or(*choices)


def consequence(native,name,a,b):
    def old(k):
        return a["balances."+k]
    def new(k):
        return b["balances."+k]
    def carry(l,m,x,y):
        watch,rest,p,q = (z.FreshInt(n) for n in ("watch","rest","before","after"))
        d = z.And(watch>=0,rest>=0,0<=p,p<=x,0<=q,q<=y,watch+rest+x<=l)
        # These are arbitrary disjoint membership sums, not an assumption
        # about the post aggregate or about the admission of the step.
        t = native("history_members",a["balances.key"],
            dict(removed=x,added=y,pick_old=p,pick_new=q,next_limit=m),
            dict(limit=l,total=watch+rest+x,selected=watch+p))
        # CountsAreExact starts at zero for a new market. Recover
        # equality for a complete enumeration without requiring it
        # for arbitrary subsets in either statement of Sane.
        exact = (z.Implies(watch+rest+x==l,t.total==t.limit)
                 if name in ("count_market","count_trade") else True)
        return d,z.And(t.admit,exact,t.limit==m,t.selected==watch+q,
                       t.total==watch+rest+y,t.selected<=t.total,t.total<=t.limit)
    def extend(before,after,charge):
        # Keep the mathematical tally and the saturating representation
        # separate. The next constructor reads both fields of this ticket.
        first,gone = z.FreshInt("initial"),z.FreshInt("gone")
        d = z.And(0<=first,first<=MAX,gone>=0,first<=before+gone)
        t = native("booked_tally",a["balances.key"],dict(initial=first,charge=charge),
                   dict(spent=least(gone,MAX),remaining=sub(first,gone)))
        return d,z.And(t.admit,t.spent==least(gone+charge,MAX),
            t.remaining==sub(first,gone+charge),t.remaining<=after,first<=after+gone+charge)
    if name=="sane_holdings":
        yield carry(old("total"),new("total"),old("part"),new("part"))
    elif name=="count_trade":
        for c in ("long","short","count"):
            l,x = "market_"+c,"pair_"+c
            yield carry(old(l),new(l),old(x),new(x))
    elif name=="count_market":
        for k,side in (("long_raw",1),("short_raw",2),("legs",0)):
            def at(get):
                if side:
                    return z.If(get("side")==side,get("units"),0)
                return z.If(get("side")==0,0,1)
            yield carry(old(k),new(k),at(old),at(new))
    elif name=="vault_record":
        def money(get):
            return sum(get(k) for k in ("capital","locked","pool","cross","rewards","buffer"))
        yield carry(old("vault"),new("vault"),money(old),money(new))
    elif name=="lock_floor":
        floor = z.FreshInt("floor")
        d,q = extend(least(old("locked"),floor),least(new("locked"),floor),a["loss"])
        yield z.And(d,0<=floor,floor<=a["margin"]),q
    elif name=="buffer_floor":
        floor = a["floor"]
        charge = z.If(new("legs")<old("legs"),sub(old("buffer"),new("buffer")),0)
        d,q = extend(least(old("buffer"),floor),least(new("buffer"),floor),charge)
        yield d,z.And(q,new("paid")==charge)
    else:
        require(name=="gain_funds","unexpected history relation")
        selected = z.FreshInt("unchanged")
        included = z.FreshBool("receiving")
        prior = selected+z.If(included,a["claim"],0)
        charge = z.If(included,a["paid"],0)
        d,q = extend(least(old("funds"),prior),least(new("funds"),prior-charge),charge)
        yield z.And(d,selected>=0,selected+a["claim"]<=old("outstanding")),q


def same_observation(lhs,rhs,label):
    # Python can dispatch x == IntVal(0) to the subclass on the
    # right, whereas substituting zero in an existing x == y leaves
    # it on the right. Only permit symmetry at the result equalities.
    # Never swap sides of a guard, change a value or drop a conjunct.
    if z.eq(lhs,rhs):
        return
    require(z.is_or(lhs) and z.is_or(rhs),"history alternatives "+label)
    flips = 0
    for p,q in zip(lhs.children(),rhs.children(),strict=True):
        require(z.is_and(p) and z.is_and(q) and p.num_args()==q.num_args()==2 and
                z.eq(p.arg(0),q.arg(0)),"history guard "+label)
        left,right = p.arg(1),q.arg(1)
        require(z.is_and(left) and z.is_and(right),"history outputs "+label)
        for x,y in zip(left.children(),right.children(),strict=True):
            if not z.eq(x,y):
                require(z.is_eq(x) and z.is_eq(y) and z.eq(x.arg(0),y.arg(1))
                        and z.eq(x.arg(1),y.arg(0)),"history output "+label)
                flips += 1
    require(flips>0,"unexplained source difference "+label)
    print("History equality symmetry",label,flips,flush=True)


def instantiate(project,native):
    proved,results = {},defaultdict(list)
    for name,label,before,after,agrees in HISTORY.pop(project,[]):
        signature = (name,tuple(before),tuple(after))
        if signature not in proved:
            a = {k:z.FreshInt("pre") for k in before}
            b = {k:z.FreshInt("post") for k in after}
            accepted = branch(project,name,a,b)
            rules = []
            for i,(premises,goal) in enumerate(consequence(native,name,a,b)):
                prove("History source cut "+name+" "+str(i),z.And(accepted,premises),
                      goal,timeout_ms=60_000)
                rules.append(z.Implies(premises,goal))
            require(rules,"empty induction rule")
            proved[signature] = a,b,z.Implies(accepted,z.And(*rules))
        a,b,lemma = proved[signature]
        mapping = [(v,val(before[k])) for k,v in a.items()]
        mapping.extend((v,val(after[k])) for k,v in b.items())
        application = z.substitute(lemma,*mapping)
        same_observation(application.arg(0),agrees,label)
        results[name].append(label)
    expected = dict(
        sane_holdings=["Sane gains "+str(t) for t in (10,11,12,13,15,17,23)],
        count_market=["Exact.Counted "+str(t) for t in (10,12,13,17)],
        count_trade=[f"Exact {t} raw bases and active positions" for t in (11,15,23)],
        vault_record=["Never 5 payment "+str(t) for t in (6,7,8,9,21,24,25)],
        buffer_floor=["BankruptcyBufferStays "+str(t) for t in ("frame",8,12,24,25)],
        lock_floor=["NoRugText.LockStays "+s for s in
            ["walk 10","walk 12","takeover taker"]+
            [f"trade {t} side {i}" for t in (11,23) for i in range(2)]],
        gain_funds=["NoRugText.GainsStayBacked payment "+str(t) for t in (10,11,12,15,23)])
    for name,items in expected.items():
        require(sorted(results[name])==sorted(items),("history writers",name,results[name]))
    print("History source substitutions", {k:len(v) for k,v in results.items()},flush=True)
    return dict(results)
