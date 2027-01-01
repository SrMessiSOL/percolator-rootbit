"""Compose Exit on the same market book, recipient and holder lists.

Use the discharged call relations at the decoded source boundary. The
choice of calls and their necessary input bounds come from exit_path,
exit_route and release. This fold consumes those steps, rather than
requiring that one holder or one recipient occur at every step. Assume
the cited Sane, CountsAreExact and external account frames. NoGainCut
is used only on the PaidOut part of the conclusion.
"""
import json
import z3 as z
from backing_invariants import MAX, least, prove, require, words
from current_no_rug import relation
from current_trading import observe


def market(project,refs):
    a,b,book = relation(project,"exit_pending",refs)
    c,d,resolve = relation(project,"exit_release",refs)
    initial,removed,added,tail = z.Ints("first_due prefix_kept prefix_now suffix_kept")
    head = a["balances.gain"]
    # Sane bounds the sum of gainKept. Counted is exact for units and
    # active legs only. Keep any excess in both versions of the book.
    surplus = z.Int("surplus")
    rest = surplus+tail
    base = z.And(words(initial),added==0,removed==0,tail>=0,surplus>=0,initial==rest)
    prove("Exit empty booking prefix",base,z.And(initial==rest+removed,initial==rest+added))
    step = z.And(book,words(initial),removed>=0,added>=0,tail>=0,surplus>=0,
                 initial==rest+head+removed,a["balances.owed"]==rest+head+added)
    prove("Exit booking prefix over native writes",step,z.And(
        initial==rest+(removed+head),b["owed"]==rest+(added+b["gain"]),
        b["owed"]+b["pending"]<=MAX,b["pending"]==a["balances.pending"]-a["rise"],
        b["gain"]==z.If(head+a["rise"]>=a["fall"],head+a["rise"]-a["fall"],0)))
    complete = z.And(step,tail==0,b["pending"]==0)
    # Wind-down does not pay these gains. Clearing frees only locks.
    # An empty holder list leaves the original denominator untouched.
    for name,pre,gains,kept,post in (("empty",z.And(base,tail==0),added,removed,initial),
            ("last",complete,added+b["gain"],removed+head,b["owed"])):
        final = z.And(pre,resolve,c["balances.gains"]==post)
        owed = initial+gains-kept
        prove("Exit owedThen and ratio "+name,final,z.And(
              d["status"]==2,d["denominator"]==owed,d["numerator"]<=owed,
              least(c["starting_pool"],owed)<=d["numerator"],d["gains"]==surplus+gains))
    prove("Exit empty holders permit positive residual debt",z.And(
          base,tail==0,initial>0,resolve,c["balances.gains"]==initial),
          z.And(d["denominator"]==initial,d["gains"]==surplus))


def holder(project,refs):
    a,b,claim = relation(project,"exit_collect",refs)
    c,d,place = relation(project,"exit_path_claim",refs)
    f,g,floor_step = relation(project,"exit_floor",refs)
    start,loss,also,paid = z.Ints("initial_money loss_now additional_risk gains_paid")
    cash = a["balances.capital"]
    share = a["share"]
    floor = z.If(start>=loss+also,start-loss-also,0)
    # Prove the base with the loss lemma (also is zero on a DEX
    # exit). The natural sums of losses and risk are not truncated.
    base = z.And(words(start,cash),loss>=0,also>=0,start<=cash+loss+also)
    prove("Exit base after last clear",base,z.And(words(floor),floor<=cash))
    prefix = z.And(words(start),loss>=0,also>=0,paid>=0,floor+paid<=cash)
    dom = z.And(prefix,claim,place,floor_step,
          c["balances.capital"]==cash,c["balances.total"]==a["balances.owed"],
          c["balances.gain"]==a["balances.gain"],c["share"]==share,
          f["balances.credit"]==floor+paid,f["balances.cash"]==cash,f["share"]==share)
    prove("Exit PaidOut increment with fixed ratio",dom,z.And(
        b["numerator"]==a["balances.numerator"],b["denominator"]==a["balances.denominator"],
        b["gain"]==0,b["owed"]==d["total"],b["capital"]==d["capital"],
        d["capital"]==g["cash"],g["credit"]==floor+paid+share,
        start+paid+share<=g["cash"]+loss+also))
    prove("Exit PaidOut zero denominator",z.And(dom,b["denominator"]==0),
          z.And(share==0,g["cash"]==cash))
    return observe(project,"exit_paid",4,dict(share=share),
        dict(floor_money=floor,gained=paid,capital=cash),
        dict(floor_money=floor,gained=paid+share,capital=d["capital"]),dom,
        "Exit gain shares after all losses")


def leave(project,refs):
    a,b,withdraw = relation(project,"exit_path_leave",refs)
    watch,destination,initial,spent,pending,elsewhere = z.Ints(
        "watched recipient first_balance already_sent still_to_send other_due")
    hit = watch==destination
    current = initial+spent
    prior = a["balances.vault"]
    sent = a["sent"]
    # A portfolio occurs once but its destination may repeat. Track an
    # arbitrary destination, through every element of asking.
    prefix = z.And(words(initial),spent>=0,pending>=0,elsewhere>=0,
                   pending+elsewhere<=prior,current+pending<=MAX)
    delta = z.If(hit,sent,0)
    received = z.If(hit,b["tokens"],current)
    transition = z.And(withdraw,prefix,delta<=pending,sent-delta<=elsewhere,
        z.Implies(hit,z.And(a["balances.tokens"]==current,a["still_owed"]==pending-sent)))
    prove("Exit Leave.step paidTo prefix",transition,z.And(
        received==initial+spent+delta,received+pending-delta<=MAX,b["capital"]==0,
        pending-delta+elsewhere-(sent-delta)<=b["vault"]))
    prove("Exit last payment to shared destination",
          z.And(transition,hit,pending==sent,spent>0),received==initial+spent+pending)
    # Skipping a zero-capital portfolio cannot change any paidTo sum.
    skipped = z.Int("skipped_capital")
    prove("Exit asking skips zero only",z.And(prefix,skipped==0),
          z.And(current+z.If(hit,skipped,0)==current,pending+elsewhere<=prior-skipped))


def verify(project,history):
    refs = {}
    market(project,refs)
    proof = holder(project,refs)
    leave(project,refs)
    used = {}
    for name in ("release","exit_route","exit_path"):
        report = json.loads((project/("current-"+name+".json")).read_bytes())
        for key,digest in report["source_sha256"].items():
            require(digest==history["selectors"][key]["source_sha256"],"changed Exit input "+key)
        for spec in report["contracts"]:
            file = spec["file"]
            if file in refs:
                require(spec["sha256"]==refs[file] and spec["verification"]["status"]=="proved",
                        "Exit projection "+file)
                used[file] = name
    require(set(refs)==set(used),"unverified Exit induction")
    return dict(targets=["Exit.EverybodyCanLeave","Exit.NobodyStuckEver",
                         "Exit.EverybodyLeavesADeadMarket","Exit.EverybodyLeavesTheDex"],
                contracts=[proof],scope=__doc__,uses=used,relations=refs,
                history_proved=False,formal_equivalence=False)
