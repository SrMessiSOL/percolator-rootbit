"""Exit.EverybodyCanLeave on the loaded portfolio and token model.

The list has distinct portfolio keys. Destinations may repeat. Assume the
reached-state SumsExact and vault coverage facts, live typed accounts,
TokenInOrder, CanReceive for asking only, OnlyItSigns and the classic SPL
transfer/frame semantics. A successful instruction preserves the slot.
The induction uses no bound on the list length. Establishing these
premises for Reached and constructing the chain-level Leave remain open.
"""
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_exit import bound, sums_exact, zero_balances
from current_withdraw import instantiate
from rootbit_observations import observations
from source_lookup import FLAG, parse


def induction():
    # Fix any token account k. The invariant relates a prefix and suffix
    # of the original list. due(k) counts every occurrence, including a
    # later payment to the current destination.
    initial, original, total, due = z.Ints("initial original total due")
    paid, to_k, free, tail, later = z.Ints("paid to_k free tail later")
    same = z.Bool("recipient_is_k")
    def inv(vault, balance, sent, credit, rest, owed):
        return z.And(words(vault,balance), sent>=0, credit>=0, credit<=sent,
                     rest>=0, owed>=0, owed<=rest, vault+sent==initial,
                     balance==original+credit, total==sent+rest, due==credit+owed,
                     rest<=vault, balance+owed<=MAX)
    start = z.And(words(initial,original), total>=0, due>=0, due<=total,
                  initial>=total, original+due<=MAX)
    prove("Exit empty prefix", start, inv(initial,original,0,0,total,due))
    v,b = z.Ints("remaining current_receipt")
    delta = z.If(same,free,0)
    step = z.And(inv(v,b,paid,to_k,tail+free,later+delta),
                 words(free), tail>=0, later>=0, later<=tail)
    prove("Exit arbitrary prefix and recipient", step, z.And(
          v>=free, b+delta<=MAX, inv(v-free,b+delta,paid+free,to_k+delta,tail,later)))
    prove("Exit final vault and payment", inv(v,b,paid,to_k,0,0),
          z.And(v+total==initial,b==original+due))
    # A skipped portfolio induces no instruction or destination requirement.
    flag = z.Int("skipped_bankruptcy")
    prove("Exit asking filters zero", z.And(step, free==0, words(flag)),
          z.And(v-free==v,b+delta==b,z.If(free==0,flag,0)==flag))


def verify(project):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    source, digest = bound(project,build,rows,"7","lookup.root","Withdraw.withdrawEntry",False)
    w,leg = parse(source,current=True,withdraw_all=True)
    domains,oks,_,active,_,_ = zip(*(instantiate(w,leg,i) for i in range(8)))
    vault,received,tail,same = z.Ints("batch_vault batch_received tail_due same_due")
    cap,locked = ("portfolio",104,8), ("portfolio",112,8)
    free = w.before[cap]
    # NoOpenPosition is weaker than positions = []. An occupied flat leg
    # with a pending gain is allowed and never triggers a market lookup.
    domain = z.And(*w.domain,*domains,z.Not(z.Or(*active)),w.signed,
        w.ix[0,1]==7,w.ix[1,8]==MAX,
        *(w.meta[r]["lamports"]>0 for r in ("dex","portfolio","destination","vault")),
        w.before["dex",0,4]==int.from_bytes(b"PDEX","little"),
        w.before["portfolio",0,4]==int.from_bytes(b"PFLO","little"),
        w.before["portfolio",8,32]==w.meta["dex"]["key"],
        w.before["portfolio",40,32]==w.meta["owner"]["key"],
        w.before["dex",8,32]==w.meta["mint"]["key"],
        w.before["dex",40,32]==w.meta["vault"]["key"],
        sums_exact(w),
        free>0, words(vault,received), tail>=same, same>=0,
        vault>=free+tail, received+free+same<=MAX)
    prove("Exit NoOpenPosition implies zero sums",domain,zero_balances(w))
    require(w.written=={cap,FLAG},"leave writes outside the header")
    effect = z.And(w.ok,*oks,*w.effects.values(),w.qty==free,
                   w.after[cap]+w.after[locked]==0,w.after[FLAG]==0,
                   *(v==w.before[k] for k,v in w.after.items() if k not in (cap,FLAG)))
    prove("Exit asking ALL leaves positions unchanged",domain,effect)
    first = w.before["portfolio",136,8]
    prove("Exit flat leg and repeat recipient",z.And(domain,first%256==1,
          first/256%256==0,w.before["portfolio",136+64,8]>0,same>0),effect)
    spec = observations(project,"leave_batch",8,
        {"amount":w.ix[1,8],"tail_due":tail,"same_due":same,
         "balances.key":w.meta["portfolio"]["key"],"authority.key":w.meta["owner"]["key"],
         "balances.capital":free,"balances.locked":w.before[locked],"balances.vault":vault,
         "balances.received":received,"balances.bankrupt":w.before[FLAG]},
        {"balances.capital":w.after[cap],"balances.locked":w.after[locked],
         "balances.vault":vault-w.qty,"balances.received":received+w.qty,
         "balances.bankrupt":w.after[FLAG]},"authority",domain,"Exit.EverybodyCanLeave")
    induction()
    return dict(selector=7,source_sha256=digest,contracts=[spec],
                target="Percolator.Core.Audit.Exit.EverybodyCanLeave",scope=__doc__,
                history_proved=False,formal_equivalence=False)
