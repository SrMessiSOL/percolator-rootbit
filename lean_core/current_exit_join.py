"""Exit at the 16 -> 17 -> 7 boundary.

Resolve a cleared winding market, or resume an existing resolved book.
Use its actual balances and fixed quotient for the next occupied flat
position. Carry the post-claim capacity to another holder, and the
post-claim capital to the owner's ALL request when this is their final
position. The only nonlinear operation is the generated wide floor. Its
word bound and residual coverage are proved separately before instantiating
the checked affine calls. No share or successful call is a plan input.

Uses the loaded, distinct records and frames of current_exit_history,
Sane, ExactCounts (Covered on entry to an already resolved market), and
VaultCovers. The withdrawal specialization uses TokenInOrder, CanReceive,
room for the original vault and the owner signature. This link starts at
the exhausted clearing suffix and uses the selected physical position.
It does not model complete transactions, external token code or compilation.
"""
import json
from types import SimpleNamespace

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_exit_history import Native, keys, payment, MKTP, PFLO
from source_claim import Claim, M, promises
from source_market import fits


def funds(m):
    return m.pool+m.cross+m.buffer+m.rewards


def arithmetic():
    # The source computes a Euclidean quotient only for positive d.
    # No premise about a selected floor value is needed.
    x,d = z.Ints("product divisor")
    q = x/d
    prove("Exit generated positive-denominator quotient",z.And(x>=0,d>0),
          z.And(q>=0,q*d<=x,x<(q+1)*d),"QF_NIA",timeout_ms=60_000)
    g,t,p,n,d,q = z.Reals("gain total pool numerator denominator quotient")
    resolved = z.And(p>=0,t>=0,n>=0,n<=p,n<=t)
    prove("Exit Resolve post supplies Covered",resolved,t*n<=p*t,"QF_NRA")
    inputs = z.And(0<g,g<=t,t<=MAX,n>=0,n<=d,d<=MAX,p>=0,
                   t*n<=p*d,q>=0,z.If(d==0,q==0,z.And(q*d<=g*n,g*n<(q+1)*d)))
    prove("Exit quotient fits and the remaining suffix stays Covered",inputs,z.And(
        g*n<2**128,q<=MAX,q<=g,q<=p,
        (t-g)*n<=z.If(t==g,0,p-q)*d),"QF_NRA")


def fixed_share(project,gain,m):
    # Obtain both operands from the expression checked by current_claims,
    # specialized at the outputs of this resolution (or a previous claim).
    p = Claim((project/"claim_resolved.root").read_text(encoding="ascii"))
    _,_,product,ratio = promises(p)
    terms = ((p.leg[64,8],gain),(p.before[M,408,8],m.numerator),
             (p.before[M,416,8],m.denominator))
    wide = z.substitute(product,*terms)
    divided = z.substitute(ratio,*terms)
    require(z.eq(wide,gain*m.numerator) and z.eq(divided,wide/m.denominator),
            "Exit unbound generated quotient")
    return z.If(m.denominator==0,0,divided)


def join(native,project):
    p,m,dex,j,now,since,rent,sol = z.Ints(
        "portfolio market exchange slot_index later since market_sol portfolio_sol")
    gain,others,capital,locked,vault,lent,num,den = z.Ints(
        "gain remaining_gains cash locked vault lent prior_num prior_den")
    pool,cross,buffer,rewards = z.Ints("pool cross buffer rewards")
    tags = dict(zip(("cross_key","buffer_key","reward_key"),z.Ints("ic ib ir")))
    due = gain+others
    # 'others' includes the residual totalPosPnl beyond all positions.
    # A positive row exists exactly on the branch that submits 17.
    base = z.And(keys(p,m,dex),p!=m,words(j,now,since,rent,sol,gain,others,capital,
          locked,vault,lent,num,den,pool,cross,buffer,rewards,due),j<8,
          gain>0,rent>0,sol>0,vault<MAX,capital+locked+pool+cross+buffer+rewards<=vault,
          *(z.Or(t==0,t==1) for t in tags.values()))
    r = native("resolve_ratio",m,dict(tag=16,role_count=1,ix_bytes=1,market_bytes=472,
          market_rent=rent,is_writable=1,is_owned=1,marker=MKTP,slot=now,
          oi_long=0,oi_short=0,basis_long=0,basis_short=0,positions=0,**tags),
          dict(status=1,wind_down_slot=since,gains=due,lent=lent,numerator=num,
               denominator=den,pool=pool,cross=cross,buffer=buffer,rewards=rewards))
    fresh = z.Bool("needs_resolution")
    pre = z.And(base,z.If(fresh,since<now,z.And(num<=den,lent==0)))
    # Do not identify any mutable field of the two calls by an assumption.
    # A pre-resolved market keeps its original quotient across its suffix.
    original = dict(status=z.IntVal(2),pool=pool,cross=cross,buffer=buffer,rewards=rewards,
                    gains=due,numerator=num,denominator=den,lent=lent)
    at = SimpleNamespace(**{k:z.If(fresh,getattr(r,k),v) for k,v in original.items()})
    supplied = z.And(at.status==2,at.lent==0,at.gains==due,
           at.numerator<=at.denominator,capital+locked+funds(at)<=vault,
           words(at.gains,at.numerator,at.denominator,at.pool,at.cross,at.buffer,at.rewards))
    prove("Exit exhausted clearing suffix supplies the native claim book",pre,z.And(supplied,
          z.Implies(fresh,z.And(r.admit,at.denominator==due,
                at.numerator==least(pool,due),at.numerator<=at.pool)),
          z.Implies(z.Not(fresh),z.And(at.denominator==den,at.numerator==num))),
          timeout_ms=60_000)
    # Replace the one exact division by a bound variable for the affine
    # solver. The universal proof is specialized to the actual source
    # term below. arithmetic() proves the range and preserved coverage.
    exact = fixed_share(project,gain,at)
    pay = z.FreshInt("source_quotient")
    interval = z.And(pay>=0,pay<=gain,pay<=at.pool,z.Implies(at.denominator==0,pay==0))
    active,serial,index,flags = z.Ints("occupied market_id entry other_flags")
    legs = z.IntVector("physical_market",4)
    typed = z.And(0<active,active<256,words(serial,index,*legs),fits(flags,6),
            m==sum(v*2**(64*i) for i,v in enumerate(legs)))
    # All position words are those of the same physical slot. Take the
    # low quotient limb directly since the interval gives a zero high one.
    c = native("claim_settle",m,dict(tag=17,slot=j,portfolio_bytes=904,
          portfolio_rent=sol,market_rent=rent,market_marker=MKTP,portfolio_marker=PFLO,
          status=at.status,market_dex=dex,portfolio_dex=dex,active=active,side=0,
          row_market=m,basis=0,locked=0,gain=gain,denominator=at.denominator,
          quotient_low=pay,quotient_high=0,**tags),
          dict(capital=capital,gains=at.gains,pool=at.pool,cross=at.cross,
               buffer=at.buffer,rewards=at.rewards))
    wipe = native("claim_clear",p,dict(slot=j),
          dict(flags=active+65536*flags,serial=serial,basis=0,index_value=index,
               gain=gain,maintenance=0,initial=0,locked=0,
               **{"market"+str(i):x for i,x in enumerate(legs)}))
    checked = native("exit_collect",p,dict(share=pay),
          dict(capital=capital,gain=gain,owed=at.gains,pool=at.pool,
               numerator=at.numerator,denominator=at.denominator))
    result = z.And(c.admit,wipe.admit,checked.admit,
        c.capital==capital+pay,c.capital==checked.capital,
        c.gains==others,c.gains==checked.owed,
        c.pool==z.If(others==0,0,at.pool-pay),c.pool==checked.pool,
        c.capital+funds(c)==capital+funds(at),
        c.capital+locked+funds(c)<=vault,checked.numerator==at.numerator,
        checked.denominator==at.denominator,
        *(v==0 for k,v in vars(wipe).items() if k!="admit"))
    dom = z.And(pre,typed,interval)
    prove("Exit actual 16 to 17 without a separate settlement snapshot",dom,result,
          timeout_ms=60_000)
    # Apply exactly the same checked statement to the generated term.
    # Lifting it back must recover the affine statement on *both* sides.
    statement = z.Implies(dom,result)
    application = z.substitute(statement,(pay,exact))
    require(z.eq(z.substitute(application,(exact,pay)),statement),"Exit quotient specialization")

    # The original vault and token balances persist over the unsigned
    # phase. On this holder's final claim, spend the actual new capital.
    # The caller may follow an arbitrary prefix of other signed withdrawals.
    # Reserve the entire unused vault as a bound on this recipient's tail.
    pid,owner,to,mint,box,token = z.Ints("pid owner destination mint vault_key token")
    recipient,already,credited,flag = z.Ints("old_tokens already_paid to_here bankrupt")
    d,word,roles = payment(pid,now,dex,p,owner,to,mint,box,token)
    before = vault-already
    received = recipient+credited
    # The spent prefix is disjoint from this holder by the leaver list.
    # VaultCovers applies at the holder's turn, even if the same token
    # account was credited earlier. Show feasibility also with no prefix.
    owner_pre = z.And(keys(pid),roles,words(recipient,already,credited),fits(flag,4),
        credited<=already,recipient+vault<=MAX,locked==0)
    prove("Exit claim supplies the first withdrawal without assuming capacity",
          z.And(dom,owner_pre,already==0),z.And(
          c.capital<=before,received+c.capital<=MAX),timeout_ms=60_000)
    tail = before-c.capital
    batch = native("leave_batch",p,dict(amount=word,tail_due=tail,same_due=tail),
          dict(capital=c.capital,locked=wipe.locked,vault=before,received=received,
               bankrupt=flag),("authority",d.sg[0]))
    submitted = c.capital>0
    post = z.And(z.Implies(submitted,z.And(batch.admit,batch.capital==0,
        batch.bankrupt==0,batch.vault==tail,batch.received==received+capital+pay)),
        z.Implies(z.Not(submitted),z.And(capital==0,pay==0,tail==before)))
    turn = z.And(dom,owner_pre,already+capital+pay<=vault)
    prove("Exit 17 capital is the ALL amount at the same holder",turn,post,
          timeout_ms=60_000)
    bound = z.Implies(turn,post)
    joined = z.substitute(bound,(pay,exact))
    require(z.eq(z.substitute(joined,(exact,pay)),bound),"Exit debit specialization")


def verify(project,history):
    native = Native(project,history)
    links = json.loads((project/"current-exit_link.json").read_bytes())
    require(links["source_sha256"]==native.hashes and links["uses"],
            "Exit stale bridge")
    checks = json.loads((project/"current-source.json").read_bytes())["checks"]
    contracts = []
    for label,key in (("current_resolve","16"),("current_claims","17")):
        report = checks[label]
        require(report["source_sha256"]==native.hashes[key],"Exit changed source "+key)
        for spec in ([report["contract"]] if key=="16" else report["contracts"]):
            require(spec["verification"]["status"]=="proved" and
                    spec["verification"]["accepting_paths"],"missing "+label)
            native.checked[spec["file"]] = label,spec["sha256"]
            contracts.append(spec)
    arithmetic()
    join(native,project)
    require({c["file"] for c in contracts}<=native.used.keys(),"Exit join missing relation")
    return dict(contracts=contracts,targets=["Exit.NobodyStuckEver",
        "Exit.EverybodyLeavesADeadMarket","Exit.EverybodyLeavesTheDex"],
        scope=__doc__,source_sha256=native.hashes,uses=native.used,
        history_proved=False,formal_equivalence=False)
