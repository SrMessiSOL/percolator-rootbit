"""Native composition of NoRugText's four clauses on decoded records.

Read the accepting path relations from the already checked Rootbit
contracts. A step of Tallied consumes the OLD remaining guarantee, never
a new estimate of the initial lock, group backing or buffer. Local grants
are independent. The watched group and the watched floor need not survive
the same histories. Tallies are unbounded naturals. No restriction on the
age, length or total losses of a history is used here.

Model boundary: Sane and VaultCovers at the visits, NoRug's continued
identity, the corresponding local branch and frame proofs, storage,
lookups, exact division cuts and the assumed effects of the loader and
external calls. This lifts the local record facts. It does not derive
those facts from Reached for all chain transitions.
"""
from hashlib import sha256
import json
from pathlib import Path

import z3 as z
from rb import ir
from rb.language import Program
from rb.verify import paths, verify as check

from backing_invariants import MAX, least, prove, require, words
from current_core import TAGS
from current_trading import observe
from current_tallied import cost
from current_backed import sub


def relation(project,name,refs):
    # No guards or postconditions are supplied by the caller. All
    # alternatives are read back from the exact native contract in CI.
    file = name+".root"
    raw = (project/file).read_bytes()
    require(raw==Path(__file__).with_name(file).read_bytes(),"changed "+file)
    p = Program(ir.encode(raw.decode("utf8")))
    stats = check(p)
    require(stats["status"]=="proved" and stats["accepting_paths"],"unproved "+name)
    refs[file] = sha256(raw).hexdigest()
    args,out,alternatives = {},{},[]
    for s in paths(p):
        if not args:
            args = {k:z.FreshConst(v.sort()) for k,v in s.initial.items()}
            out = {k:z.FreshInt("post_"+k) for k in p.accounts["balances"].fields}
        require(s.initial.keys()==args.keys(),"path signature "+name)
        mapping = [(v,args[k]) for k,v in s.initial.items()]
        expr = z.And(*s.conditions,*(v==s.env["balances."+k] for k,v in out.items()))
        alternatives.append(z.substitute(expr,*mapping))
    return args,out,z.Or(*alternatives)


def tallied(project,label,step,before,after,spent):
    # Invariant at the end of a prefix is residual = max(initial-gone,0).
    # The step moves to a state with at least that much still protected
    # after charging this instruction. Neither total is a machine word.
    initial,gone = z.Ints("initial_bound gone")
    base = z.And(step,words(initial,before,after),spent>=0,gone>=0)
    residual = sub(initial,gone)
    prefix = z.And(base,residual<=before)
    next_bound = sub(initial,gone+spent)
    prove("NoRug entry "+label,prefix,z.And(next_bound<=after,
          initial<=after+gone+spent,next_bound==sub(residual,least(spent,MAX))))
    return observe(project,"tallied",3,dict(spent=least(spent,MAX),after=after),
        dict(kept=residual,present=before),dict(kept=next_bound,present=after),
        prefix,"Tallied."+label)


def intervals(project,refs):
    floor,first,paid = z.Ints("floor first paid")
    start = least(floor,first)
    prove("NoRug done",z.And(floor>=0,words(first)),z.And(
          words(start),sub(start,0)==start,start<=first))
    # Time, reaping of unrelated accounts, other programs preserving
    # these fields, and unmodified positions take the same branch.
    between = tallied(project,"between",words(first),first,first,z.IntVal(0))

    a,b,r = relation(project,"lock_floor",refs)
    locked = a["balances.locked"]
    # The final lock top-up is nonnegative. Only a retained position
    # with the same side and no smaller raw basis is watched.
    bound = z.And(r,floor>=0,floor<=a["margin"],words(paid),paid>=b["locked"])
    lock = tallied(project,"LockStays",bound,least(locked,floor),least(paid,floor),a["loss"])

    a,b,r = relation(project,"buffer_floor",refs)
    old = a["balances.buffer"]
    charge = cost(old,b["buffer"],a["balances.legs"],b["legs"])
    bound = z.And(r,floor>=0,a["floor"]==least(floor,MAX))
    prove("NoRug exact paidForBroke",bound,b["paid"]==charge)
    buffer = tallied(project,"BankruptcyBufferStays",bound,
                     least(old,floor),least(b["buffer"],floor),charge)
    return [between,lock,buffer]


def gains(project,refs):
    # Arbitrary distinct group. Induction over its members, using
    # bookedIn, the old gain and the sum left in the new portfolio.
    old,new,charged,prior,book,rest = z.Ints("old new charged prior book rest")
    def inv(a,b,n):
        return z.And(a>=0,b>=0,n>=0,a<=b+n)
    prove("NoRug empty group",z.BoolVal(True),inv(0,0,0))
    loss,payment = sub(prior,book),sub(book,rest)
    prove("NoRug paid and lost fold",z.And(inv(old,new,charged),prior>=0,book>=0,rest>=0),
          inv(old+prior,new+rest,charged+payment+loss))
    a,b,r = relation(project,"gain_funds",refs)
    cash = a["balances.funds"]
    post = b["funds"]
    f,g,total = z.Ints("funds_before funds_after before_owed")
    # A repayment may only increase funds relative to the moment of
    # payment. In a walk, members other than the claimant keep the
    # same shares. Use the actual recipient branch for both cases.
    member = z.Bool("member")
    others = z.Int("other_gains")
    claim = a["claim"]
    left = claim-a["paid"]
    p = others+z.If(member,prior,0)
    q = others+z.If(member,left,0)
    debit = z.If(member,sub(prior,claim)+sub(claim,left),0)
    walk = z.And(r,words(others,prior,f,g),f<=cash,g>=post,
                 others+claim<=a["balances.outstanding"],others+prior<=MAX)
    single = tallied(project,"GainsStayBacked walk",walk,least(p,f),least(q,g),debit)

    # Trades pay both booked amounts or neither. Intersect the accepted
    # paths at the SAME funding and outstanding records. The final sum
    # of the monitored group is bounded by the post-settlement total.
    x,y,tr = relation(project,"trade_joint_gains",refs)
    joint = z.And(r,tr,x["funds"]==cash,x["balances.owed"]==a["balances.outstanding"],
                  b["outstanding"]==y["owed"],inv(old,new,charged),words(old,new,f,g),
                  new<=y["owed"],f<=cash,g>=post)
    prove("NoRug joint full payment or funding preserved",joint,
          z.Or(g>=f,new<=g))
    prove("NoRug joint nonzero payouts covered",z.And(joint,a["paid"]>0),new<=g)
    both = tallied(project,"GainsStayBacked joint",joint,least(old,f),least(new,g),charged)

    # A funded pot withdrawal preserves min(total, funds). A deposit,
    # top-up or frame can only increase it at unchanged liabilities.
    same = z.And(inv(old,new,charged),words(old,new,f,g,total),old<=total,
                 least(f,total)<=g)
    pot = tallied(project,"GainsStayBacked other",same,least(old,f),least(new,g),charged)
    return [single,both,pot]


def margins(project,refs):
    # Read the eight successful slot predicates and the actual native
    # header debit. SumsExact is the premise on the incoming portfolio.
    # Compute current initial requirements from the fresh margin inputs,
    # without assuming any cached-to-current equalities.
    a,b,ok = relation(project,"withdraw_margin",refs)
    conditions = [ok]
    required,cached,locked = [],[],[]
    for i in range(8):
        x,y,r = relation(project,"withdraw_position",refs)
        flat = z.Or(x["occupied"]==0,x["side"]==0)
        im = x["balances.cached_im"]
        lock = x["balances.locked"]
        current = z.If(flat,0,x["computed_im"])
        conditions.extend([r,z.Implies(flat,z.And(im==0,lock==0))])
        required.append(current)
        cached.append(im)
        locked.append(lock)
    successful = z.And(*conditions,a["balances.initial"]==z.Sum(cached),
                        a["balances.locked"]==z.Sum(locked))
    prove("NoRug same signature and all eight current margins",successful,z.And(
        a["signature"]==1,b["initial"]==z.Sum(required),
        b["capital"]+b["locked"]>=z.Sum(required)))


def verify(project,history):
    # Connect these path relations to the earlier *checked* source
    # reports. An unverified or stale native file cannot feed the fold.
    refs = {}
    proofs = intervals(project,refs)+gains(project,refs)
    margins(project,refs)
    sources = {}
    for name in ("lock","lending","tallied","withdraw","equity"):
        report = json.loads((project/("current-"+name+".json")).read_bytes())
        specs = report.get("contracts",[])
        if name=="equity":
            specs = [spec for case in report["selectors"].values() for spec in case["contracts"]]
        for s in specs:
            file = s["file"]
            if file in refs:
                require(refs[file]==s["sha256"] and s["verification"]["status"]=="proved",
                        "changed local relation "+file)
                sources.setdefault(file,[]).append(name)
    require(set(sources)==set(refs),"missing discharged relations "+str(set(refs)-set(sources)))
    return dict(scope=__doc__,contracts=proofs,uses=sources,relations=refs,
                targets=["NoRugText.LockStays","NoRugText.GainsStayBacked",
                         "NoRugText.BankruptcyBufferStays","Withdraw.LeavesTheInitialMargin"],
                source_sha256={str(k):history["selectors"][str(k)]["source_sha256"] for k in TAGS},
                history_proved=False,formal_equivalence=False)
