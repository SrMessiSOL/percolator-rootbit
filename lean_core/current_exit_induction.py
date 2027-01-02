"""EverybodyLeavesTheDex, from resolution through the owners' withdrawals.

Use the actual claim loop and conditional stores once per occupied physical
row. Carry the same portfolio through all eight decisions and into the
generated ALL scan. Fold the market list separately, in arbitrary order.
The two orders agree on gainsPaid. Carry the complementary DEX liabilities
through other holders' claims and an arbitrary prefix of signed payments.

Starts at the resolved-books cut of Exit. Uses Sane (including flat rows,
unique markets and the gain bound), Covered, VaultCovers, the preceding
clear/resolve frame and the token, signer and typed-account premises. The
price bound uses the preceding loss bound and, only for identifying gainNow
with each pending gain, NoGainCut. This is a decoded source induction, not
an implementation of Reached, raw EntryStep or a compiler theorem.
"""
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_exit import sums_exact, zero_balances
from current_exit_closure import ROWS, TOKEN
from current_exit_history import Native, PFLO, MKTP, instruction, keys, payment, val
from current_exit_join import arithmetic
from current_release import claim_state
from source_claim import M, P, promises
from source_lookup import FLAG, parse
from source_market import fits


CAP = P,104,8
POTS = (360,368,392,400)


def check(label,domain,*facts):
    prove("Exit DEX "+label,domain,z.And(*facts),timeout_ms=60_000)


def at(expr,pairs):
    return z.simplify(z.substitute(expr,*pairs))


def one_claim(source,native):
    """Derive a reusable implication from 17, with all guard and output terms.

    The affine proof is universal in the two values abstracted by claim_state.
    Restore the exact generated product and guarded quotient on both sides.
    arithmetic() proves the interval and the next Covered, including at d=0.
    """
    arithmetic()
    c,read,domain,effects,share = claim_state(source)
    _,post,product,division = promises(c)
    wide,q = z.Ints("share_product share_floor")
    before = lambda off:c.before[M,off,8]
    after = lambda off:read(c.after[M,off,8])
    gain,capital = c.leg[64,8],c.before[CAP]
    new_cash = read(c.after[CAP])
    paid = native("exit_collect",c.meta[P]["key"],dict(share=share),
        dict(capital=capital,gain=gain,owed=before(376),pool=before(360),
             numerator=before(408),denominator=before(416)))
    require([o for o,_ in c.clear]==list(range(0,96,8)),"17 must clear all twelve words")
    require(all(name!=P or (name,o,n)==CAP for _,(name,o,n) in c.stores),
            "unexpected claim header write")
    facts = z.And(effects,read(post["Event"]),read(post["Conservation"]),paid.admit,
        new_cash==capital+share,new_cash==paid.capital,paid.owed==after(376),
        after(376)==before(376)-gain,after(360)==paid.pool,
        after(360)==z.If(gain==before(376),0,before(360)-share),
        *(after(o)==before(o) for o in (408,416)),
        sum(after(o) for o in POTS)+share==sum(before(o) for o in POTS),
        *(read(v)==0 for _,v in c.clear))
    check("17 admission, exact pot movement and erasure",domain,facts)
    # At a subsequent holder, even one claiming from a market visited
    # above, this whole step takes place inside the complement. Preserve
    # its liability total, including unobserved portfolios and pots.
    other,rest,limit = z.Ints("complement omitted funds_limit")
    seen = z.Int("earlier_portfolio")
    stock = sum(before(o) for o in POTS)+capital
    later = z.And(domain,rest>=0,other==stock+rest,other<=limit,limit<MAX,
                  seen!=c.meta[P]["key"],seen!=c.meta[M]["key"])
    check("later 17 cannot spend a previous holder's allocation",later,
          new_cash+sum(after(o) for o in POTS)+rest==other,
          *(z.Implies(path,c.meta[name]["key"]!=seen) for path,(name,_,_) in c.stores))
    theorem = z.Implies(domain,facts)
    exact = z.If(before(416)==0,0,division)
    bound = z.substitute(theorem,(wide,product),(q,exact))
    lifted = z.substitute(z.substitute(bound,(exact,q)),(product,wide))
    require(z.eq(lifted,theorem),"17 changed arithmetic during specialization")
    return c,read,theorem,wide,q,product,exact


def physical_row(w,lemma,i,pid):
    """Specialize the same implication at slot i of the withdrawal record."""
    c,read,theorem,wide,q,product,exact = lemma
    base = ROWS[i]
    word = lambda o:w.before[P,base+o,8]
    header = word(0)
    market = sum(word(16+8*k)*2**(64*k) for k in range(4))
    occupied = header%256!=0
    gain = word(64)
    loads = {0:header%256,1:header/256%256,2:header/65536%65536,4:header/2**32,
             8:word(8),16:market,**{o:word(o) for o in (48,56,64,72,80,88)}}
    key = w.meta[P]["key"]
    d = instruction(17,pid,w.clock,p=key,m=market,position=i)
    require(tuple(mut for _,mut in d.metas)==(True,True),"17 account flags")
    # Each active position has a different market. Its values are those
    # of that book at this holder's turn. Nothing is loaded for a hole.
    book = {o:z.FreshInt("market_"+str(o)) for name,o,_ in c.before if name==M}
    rent = z.FreshInt("market_rent")
    incoming,amount,budget = (z.FreshInt(k) for k in ("capital","amount","budget"))
    top,floor = z.FreshInt("wide"),z.FreshInt("floor")
    bind = [(c.meta[M]["key"],d.metas[0][0]),(c.meta[M]["lamports"],rent),
            (c.meta[P]["key"],d.metas[1][0]),(c.meta[P]["lamports"],w.meta[P]["lamports"]),
            (c.clock,d.slot),(c.length,val(904)),(wide,top),(q,floor),
            (c.ix[0,1],val(d.data[0])),(c.ix[1,1],val(d.data[1]))]
    bind.extend((v,loads[o]) for (o,_),v in c.leg.items())
    bind.extend((v,book[o] if name==M else incoming if loc==CAP else w.before[loc])
                for loc,v in c.before.items() for name,o,_ in (loc,))
    rule = z.substitute(theorem,*bind)
    # The independent window is a consequence of Covered and the exact
    # floor. For an inactive row amount and its booked liability are zero,
    # regardless of unobserved data in the other eleven words.
    window = z.And(0<=top,top<=MAX**2,words(floor),floor<=gain,floor<=book[360],
                   z.Implies(book[416]==0,floor==0))
    pots = sum(book[o] for o in POTS)
    loaded = z.And(keys(pid),words(w.clock,incoming,w.meta[P]["lamports"]),
        w.meta[P]["lamports"]>0,w.before[P,0,4]==PFLO,
        *(fits(v,n) for (name,o,n),v in w.before.items() if name==P and o<136),
        words(*(word(o) for o in range(0,96,8))),
        z.If(occupied,z.And(market!=key,keys(key),words(rent),rent>0,
            *(fits(book[o],n) for name,o,n in c.before if name==M),
            book[0]==MKTP,book[4]==2,book[16]==w.before[P,8,32],
            header/256%256==0,word(48)==0,word(88)==0,gain>0,gain<=book[376],
            book[408]<=book[416],window,amount==floor,budget==pots),
            z.And(amount==0,budget==0)),incoming+budget<MAX)
    check("row "+str(i)+" supplies 17",z.And(loaded,occupied),
          d.unsigned(17),rule.arg(0))
    # Consume the EXACT consequent above on this branch. No poststate
    # symbol is selected to make the following guard true.
    result = z.If(occupied,at(read(c.after[CAP]),bind),incoming)
    left = z.If(occupied,sum(at(read(c.after[M,o,8]),bind) for o in POTS),0)
    row = {base+o:z.If(occupied,at(read(v),bind),word(o)) for o,v in c.clear}
    step = z.And(loaded,z.Implies(occupied,rule.arg(1)))
    summary = z.And(result==incoming+amount,words(result,amount,budget,left),
        left+amount==budget,amount<=budget,row[base]%256==0,
        *(z.Implies(occupied,x==0) for x in row.values()))
    check("row "+str(i)+" extends the portfolio prefix",step,summary)
    # Rebind this application at the generated floor. The portfolio row
    # and both operands must belong to the same physical market.
    numerator,quotient = at(product,bind),at(exact,bind)
    require(z.eq(numerator,z.simplify(gain*book[408])) and
            z.eq(quotient,z.simplify(z.If(book[416]==0,0,numerator/book[416]))),
            "17 changed market or numerator")
    applied = z.substitute(z.Implies(step,summary),(top,numerator),(floor,quotient))
    require(z.eq(z.substitute(z.substitute(applied,(quotient,floor)),(numerator,top)),
                 z.Implies(step,summary)),"17 physical floor substitution")
    return occupied,market,incoming,amount,budget,result,left,row,summary


def market_order(entries):
    # The same list of markets is traversed once, independently of the
    # physical order. AllHolders puts each pending key in the list. A
    # market with no row contributes zero. On NoGainCut each row amount
    # is gainNow times that market's own fixed ratio, rounded down once.
    k = z.Int("market_being_counted")
    seen = [z.FreshBool("visited") for _ in entries]
    hits,old,new,extra = [],[],[],[]
    for entry,prior in zip(entries,seen,strict=True):
        active,key,_,paid = entry[:4]
        hit = z.And(active,k==key)
        hits.append(hit)
        old.append(z.If(prior,paid,0))
        new.append(z.If(z.Or(prior,hit),paid,0))
        extra.append(z.If(hit,paid,0))
        check("one market list insertion "+str(len(hits)),
              z.Implies(hit,z.Not(prior)),new[-1]==old[-1]+extra[-1])
    unique = z.And(*(z.Implies(z.And(a[0],b[0]),a[1]!=b[1])
                  for i,a in enumerate(entries) for b in entries[:i]))
    check("one physical gain per listed market",unique,
          z.Sum([z.If(hit,1,0) for hit in hits])<=1)
    check("sum over all markets exhausts physical payments",
          z.And(*(z.Implies(a[0],v) for a,v in zip(entries,seen,strict=True)),
                *(z.Implies(z.Not(a[0]),a[3]==0) for a in entries)),
          z.Sum(old)==sum(a[3] for a in entries))


def fold(w,leg,entries,native,pid):
    # VaultCovers specialized to this portfolio, its distinct physical
    # markets and the complement. Include unpaid pots on the last claim.
    free = w.before[CAP]
    vault,other = z.Ints("original_vault all_other_liabilities")
    budgets = [e[4] for e in entries]
    start = z.And(words(vault,free),vault<MAX,other>=0,
                  *(b>=0 for b in budgets),free+sum(budgets)+other<=vault)
    cash,remaining,rows = free,other,{}
    facts = [start]
    for i,(_,_,incoming,amount,budget,result,left,row,summary) in enumerate(entries):
        before = z.And(*facts)
        check("fund row "+str(i)+" from the unclaimed suffix",before,
              words(cash),cash+budget<MAX)
        # Substitute this physical slot into the proved step. Normalize
        # the generated stores only by the equalities just discharged,
        # so redistribution branches never multiply across eight rows.
        bind = [(incoming,cash)]
        projected = z.And(0<=amount,amount<=budget,row[ROWS[i]]%256==0)
        check("fold actual row "+str(i),at(summary,bind),projected,
              at(result,bind)==cash+amount,at(left,bind)==budget-amount)
        facts.append(projected)
        cash += amount
        remaining += budget-amount
        rows.update(row)
    gains = sum(e[3] for e in entries)
    closed = z.And(*facts)
    check("release balance and DEX complement",closed,
          cash==free+gains,cash+remaining==free+other+sum(budgets),
          remaining>=0,cash+remaining<=vault,*(rows[o]%256==0 for o in ROWS))
    # The outgoing portfolio does not participate in later unsigned
    # claims. They simply move money inside its complement. Split that
    # same complement at an arbitrary point in the signed withdrawal list.
    already,credited,tail,same,rest,initial = z.Ints(
        "distributed credited tail_due same_due other_pots initial_tokens")
    prior,loss = z.Ints("pre_walk_money total_loss")
    held,received = vault-already,initial+credited
    split = z.And(words(initial,prior),loss>=0,prior<=free+loss,initial+vault<=MAX,
          0<=credited,credited<=already,0<=same,same<=tail,rest>=0,
          remaining==already+tail+rest)
    prefix = z.And(closed,split)
    check("repeated recipient room and tail funding",prefix,words(held,received),
          received+cash+same<=MAX,cash+tail<=held,prior+gains<=cash+loss)
    key = lambda name:w.meta[name]["key"]
    attempt,word,roles = payment(pid,w.clock,key("dex"),key(P),w.before[P,40,32],
                        key("destination"),key("mint"),key("vault"),val(TOKEN))
    args = [(w.ix[0,1],val(attempt.data[0])),(w.ix[1,8],word),
            (w.signed,attempt.sg[0]==key("owner")),(w.before[CAP],cash)]
    args.extend((w.before[P,o,8],v) for o,v in rows.items())
    read = lambda expr:at(expr,args)
    scan = []
    for o in ROWS:
        cells = [(leg.row[0],rows[o]%256),(leg.row[1],rows[o]/256%256)]
        cells.extend((leg.row[j],rows[o+j]) for j in (48,56,72,80,88))
        scan.append(at(z.And(leg.ok,z.Not(leg.look)),cells))
    setup = z.And(*w.domain,roles,keys(pid),sums_exact(w),
        *(z.Implies(w.before[P,o,8]%256!=0,w.before[P,o,8]/256%256==0) for o in ROWS),
        *(w.meta[name]["lamports"]>0 for name in ("dex",P,"destination","vault")),
        w.before["dex",0,4]==int.from_bytes(b"PDEX","little"),w.before[P,0,4]==PFLO,
        w.before[P,8,32]==key("dex"),w.before[P,40,32]==key("owner"),
        w.before["dex",8,32]==key("mint"),w.before["dex",40,32]==key("vault"))
    turn = z.And(prefix,setup)
    check("post-claim rows supply every ALL lookup",turn,
          read(zero_balances(w)),*scan,read(w.ok),read(z.And(*w.effects.values())),
          read(w.qty)==cash,read(w.after[CAP])==0,read(w.after[FLAG])==0)
    batch = native("leave_batch",key(P),dict(amount=word,tail_due=tail,same_due=same),
            dict(capital=cash,locked=read(w.before[P,112,8]),vault=held,
                 received=received,bankrupt=w.before[FLAG]),("authority",attempt.sg[0]))
    ask = cash!=0
    debit = z.If(ask,read(w.qty),0)
    check("generated payment, asking filter and gainsPaid",turn,
          z.Implies(ask,z.And(batch.admit,batch.vault==held-debit,
              batch.received==received+debit,batch.capital==read(w.after[CAP]),
              batch.bankrupt==read(w.after[FLAG]))),
          z.Implies(z.Not(ask),z.And(gains==0,free==0,debit==0)),
          held-debit==tail+rest+(vault-free-other-sum(budgets)),
          received+debit+same==initial+credited+free+gains+same,
          prior+gains<=debit+loss)


def verify(project,history):
    native = Native(project,history)
    selectors = json.loads((project/"inventory.json").read_bytes())["selectors"]
    source = lambda tag:(project/selectors[str(tag)]["output"]).read_text(encoding="ascii")
    w,leg = parse(source(7),current=True,withdraw_all=True)
    lemma = one_claim(source(17),native)
    pid = z.Int("exit_program_id")
    entries = [physical_row(w,lemma,i,pid) for i in range(8)]
    market_order(entries)
    fold(w,leg,entries,native,pid)
    specs = []
    for label in ("release","leavers"):
        report = json.loads((project/("current-"+label+".json")).read_bytes())
        specs.extend(s for s in report["contracts"] if s["file"] in native.used)
    require({s["file"] for s in specs}==set(native.used)=={"exit_collect.root","leave_batch.root"},
            "unbound DEX exit relation")
    return dict(scope=__doc__,targets=["Exit.EverybodyLeavesTheDex"],physical_slots=len(entries),
        contracts=specs,uses=native.used,source_sha256=native.hashes,
        history_proved=False,formal_equivalence=False)
