"""TradeWords.Affords at the two ends of one decoded trade.

Use the old pots, the two gains after booking but before payment, and the
signed position at the agreed size. The matcher may reverse either fill.
Only the given size is used in 11 and only the returned size in 23.
Use the companion proofs of ordered booking, division, old row selection,
credit, rounding, paired prefix and top-ups. These are scalar cuts. This
is not a proof of earlier instruction guards or external execution.
"""
import z3 as z

from backing_invariants import MAX, least, mutation, prove, require, words
from current_offer_state import same
from current_trade_path import invariant, positive, side
from trade_join import Z, ZERO, instantiate


def quote_margin(size, mark, rate, minimum, uncut):
    def amount(q):
        return (((q*mark+999999)/1000000)*rate+9999)/10000
    plain = amount(size)
    extra = z.If(uncut,ZERO,amount(Z(2))+(size+2+1999999)/2000000)
    return z.If(size==0,ZERO,z.If(plain>minimum,plain,minimum)+extra)


def forecast(e,i,read,qty,holdings,gains,orient):
    """Recreate just the six estimates, independently of the output table."""
    pos = (i,)
    for n,field in ((1,"oiLong"),(2,"rawBasisLong"),(4,"oiShort"),(5,"rawBasisShort"),
                    (6,"realizedPool"),(7,"insurance"),(8,"totalPosPnl"),(9,"insFronted"),
                    (13,"markPrice"),(14,"imBps"),(15,"mmBps"),(16,"minMm")):
        same(read(n),e.trace.initial[f"market[{i}]."+field],"forecast input "+field)
    same(qty,e.one("let","quote_size" if e.tag==23 else "arg0",pos).value,
         "agreed execution quantity")
    uncut = z.And(read(1)==read(2),read(4)==read(5))
    rate = e.trace.initial[f"market[{i}].maxFrontBps"]
    live = e.trace.initial[f"market[{i}].status"]==0
    ceiling = least(read(7)+read(9),Z(MAX))*rate/10000
    before = read(6)+least(read(7),positive(ceiling-read(9)))
    # The two old gains are in portfolio order. The booked gains are
    # in buyer/seller order. Their sums are permutation invariant.
    debt = read(8)-read(28)-read(35)+gains[0]+gains[1]
    budget = {}
    for j,s in enumerate("TM"):
        gain = orient(gains[j],gains[1-j])
        budget["estimate"+s] = z.If(z.And(live,debt>0),gain*least(before,debt)/debt,ZERO)
        long,short = holdings[j]
        def contracts(x,k):
            return z.If(read(k+1)<=read(k),x,x*read(k)/read(k+1))
        old = contracts(long,1)-contracts(short,4)
        target = old+qty if j==0 else old-qty
        size = z.If(target<0,-target,target)
        for k,n in (("mm",15),("im",14)):
            budget[k+s] = quote_margin(size,read(13),read(n),read(16),uncut)
    return {"estimate"+s:budget["estimate"+s] for s in "TM"} | {
        "upper_"+k+s:orient(budget[k+s],budget[k+"MT"[j]])
        for j,s in enumerate("TM") for k in ("mm","im")}


def scalar_proofs():
    # On each leg the old and new denominators coincide if nothing is
    # paid. Otherwise the two booked gains are fully realized. Use
    # strict upper bounds for the floors before converting to integers.
    d,g,x,y,b,a = z.Reals("debt gain pre_funds available estimate actual_credit")
    prove("Affords share before collection, unpaid",z.And(
        d>0,0<=g,g<=d,0<=x,x<=y,y<=d,0<=b,0<=a,b*d<=g*x,g*y<(a+1)*d),
        b<a+1,"QF_NRA")
    prove("Affords share before collection, paid",z.And(
        d>0,0<=g,g<=d,0<=x,x<=d,0<=b,b*d<=g*x),b<=g,"QF_NRA")
    initial,left,right,buyer,seller,mid,end = z.Ints(
        "entry_due prev_a prev_b buyer_gain seller_gain after_first after_second")
    prove("Affords denominator under either matcher permutation",z.And(
          words(initial,left,right,buyer,seller,mid,end),left+right<=initial,
          z.Or(z.And(mid==initial-left+buyer,end==mid-right+seller),
               z.And(mid==initial-right+buyer,end==mid-left+seller))),
          z.And(end==initial-left-right+buyer+seller,buyer+seller<=end))
    # Lift the post-trade allowance through both rounded-up products.
    # The exact products enter as integer cuts from the monotone product
    # lemma. Uncut and cleared rows need no allowance.
    q,r,m = z.Reals("rounded agreed rate")
    prove("Affords multiply the rounding allowance",z.And(0<=m,0<=q,q<=r+2),
          q*m<=r*m+2*m,"QF_NRA")
    u,v,w = z.Ints("cached_product agreed_product allowance_product")
    for unit in (10**6,10**4):
        def up(value):
            return (value+unit-1)/unit
        prove("Affords ceiling "+str(unit),z.And(0<=u,0<=v,0<=w,u<=v+w),
              up(u)<=up(v)+up(w))
    # The reduction premise has neither a price difference nor an
    # opening. This argument also covers a partial mutual close.
    q,l,r,mark,px = z.Ints("close_qty buyer_short seller_long mark stated")
    closed = least(q,least(l,r))
    passed = least(q-closed,z.If(l>=r,l,r)-closed)
    effective = z.If(px==0,mark,px)
    prove("Ready at the mark implies no cost or additions",z.And(
          words(q,l,r,mark,px),q>0,q<=l,q<=r,px==0),
          z.And(closed==q,passed==0,q-closed-passed==0,effective==mark))


def premises(book,old,reducing):
    # ledger() introduces witnesses for unused capacity, other liabilities
    # and the vault. None is needed here: use the sub-sum of VaultCovers
    # on the two portfolios and passed markets, including untraded pots.
    cash = sum(old["free"+s]+old["other"+s]+book["here"+s] for s in "TM")
    balance = cash+book["pots"]+book["reward"]
    scope = [words(*old.values()),book["count"]<=8,
             balance+old["other_pots"]<=MAX,
             old["other_creditT"]+old["other_creditM"]<=old["other_pots"]]
    if not reducing:
        scope.append(balance+book["exposure"]<2**64)
    clauses = {}
    for s in "TM":
        f = side(book,s)
        free,locked,mm,im,credit,stale = (old[k+s] for k in
            ("free","other","other_mm","other_im","other_credit","stale"))
        scope += [stale<=1,locked<=mm,z.Or(free==0,locked==mm),
                  mm<=2**57*(8-book["count"]),im<=2**57*(8-book["count"])]
        clauses["debt"+s] = f["debt"]<=free
        if reducing:
            scope += [f["paid"]==0,f["got"]==0,f["needs"]==0]
            continue
        cost = f["paid"]-f["got"]
        need = f["needs"]>0
        lost = f["loss"]+cost
        active = z.Or(need,cost>0)
        clauses["priced"+s] = z.Implies(active,z.And(stale==0,locked==mm))
        clauses["maintenance"+s] = z.Implies(active,lost+f["upper_mm"]<=free+f["here"])
        clauses["initial"+s] = z.Implies(need,lost+im+f["upper_im"]<=
                                        free+locked+f["here"]+credit+f["estimate"])
    if reducing:
        scope.append(book["exposure"]==0)
    return z.And(*scope),clauses


def economic_proof(tag,reducing,row,old,full,base,claim,direct):
    label = "Ready reduction" if reducing else ("CanTrade" if tag==11 else "MatcherAnswers")
    scope,clauses = premises(row,old,reducing)
    # invariant is preserved by the paired row lemma, with the two
    # ceiling and original share bounds above. It does not contain an
    # admission condition. Retain the signed cost across all rows.
    domain = z.And(invariant(row),scope,*clauses.values())
    formula = z.Implies(domain,claim)
    real,actual = premises(full,base,reducing)
    same(instantiate(formula,row|old,full|base),
         z.Implies(z.And(invariant(full),real,*actual.values()),direct),
         "pre-trade projections and all cash/finish guards use one book")
    require(claim.num_args()==16,"expected both cash and final decisions")
    prove(label+" projected entry to sixteen typed guards",domain,claim,timeout_ms=60000)
    # Regression controls use the same typed tests. Allowing a single
    # missing unit must admit a counterexample in this scalar model.
    for s in "TM":
        for k in (("debt",) if reducing else ("debt","initial","maintenance")):
            target = k+s
            equation = clauses[target]
            inequality = equation if k=="debt" else equation.arg(1)
            lhs,rhs = inequality.children()
            relaxed = z.And(invariant(row),scope,lhs==rhs+1,
                            *(v for name,v in clauses.items() if name!=target))
            mutation(label+" one unit short "+target,relaxed,claim,z.Not(equation))
    return dict(target=label,guards=claim.num_args(),candidate_rows=16,
                weakened_by_one=2 if reducing else 6,scope=__doc__,formal_equivalence=False)
