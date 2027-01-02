"""Owner exits on a common map of decoded records.

Specialize SumsExact and VaultCovers at the leavers. Check the actual
withdrawal and its eight reads without any oracle or quotient hypotheses.
Use the generated writes in the next member's reads, including for a
repeated destination. At the empty table use that same withdrawal, even
at zero, as the input to the generated owner close.

This is the signed part of Exit. It uses the Reached consequences proved
on decoded projections, the token and owner premises of Exit and the
SPL and account-close primitive semantics. It does not establish the
unsigned release schedule, the ABI loader, or an SVM simulation.
"""
import json

import z3 as z
from rb.language import address

from backing_invariants import MAX, prove, require, words
from current_exit import sums_exact, zero_balances
from current_exit_history import Native, instruction, keys, payment, val
from current_records import PFLO
from source_close import Close
from source_lookup import FLAG, parse
from source_market import fits
from source_payout import SPL


SOL, SIZE, PROGRAM, EXEC = -1, -2, -3, -4
TOKEN = int.from_bytes(address(SPL), "little")
ROWS = tuple(range(136, 904, 96))


def check(label, pre, *goals):
    prove("Exit records " + label, pre, z.And(*goals), "QF_UFLIA", timeout_ms=45000)


def receive(r, dex, p, dest):
    mint, vault, owner = r(dex,8), r(dex,40), r(p,40)
    return z.And(z.Distinct(dex,p,owner,dest,mint,vault,TOKEN),
                 r(dest,SIZE)==165,r(dest,PROGRAM)==TOKEN,r(dest,EXEC)==0,
                 r(dest,0)==mint,r(dest,108)==1,r(dest,109)==0,r(dest,SOL)>0)


def exchange(r, pid, dex):
    mint, vault = r(dex,8), r(dex,40)
    return z.And(
        r(dex,PROGRAM)==pid,r(dex,SIZE)==80,r(dex,0)==int.from_bytes(b"PDEX","little"),
        # TokenInOrder.
        r(mint,PROGRAM)==TOKEN,r(mint,SIZE)==82,r(mint,45)==1,
        r(mint,44)==r(dex,5),r(vault,EXEC)==0,r(vault,108)==1,
        # VaultIsThere at this very vault, including self-authorization.
        r(vault,PROGRAM)==TOKEN,r(vault,SIZE)==165,r(vault,SOL)>0,
        r(vault,0)==mint,r(vault,32)==vault,r(vault,72)==0,
        r(vault,109)==0,r(vault,129)==0)


def instance(expr, pairs):
    return z.simplify(z.substitute(expr,*pairs))


def store(r, updates):
    def at(key, offset):
        x = r(key,offset)
        for k,o,value in updates:
            x = z.If(z.And(key==k,offset==o),value,x)
        return z.simplify(x)
    return at


def lists():
    # Simultaneous induction for the whole suffix and its restriction
    # to one destination. Neither sum is an independent transaction input.
    free, locked, total, owed, paid = z.Ints("free locks total owed paid")
    key, to = z.Ints("address to")
    def inv(t,o,p):
        return z.And(0<=p,p<=t,t<=o)
    check("empty owedByAll and paidTo",z.BoolVal(True),inv(0,0,0))
    ask = free!=0
    credit = z.If(z.And(ask,key==to),free,0)
    check("cons of owedByAll, free and paidTo",z.And(inv(total,owed,paid),words(free,locked)),
          inv(free+total,free+locked+owed,paid+credit),
          credit==z.If(key==to,free,0))
    # The common stronger room hypothesis in the two market exits
    # entails exactly the per-recipient premise of EverybodyCanLeave.
    tokens, vault = z.Ints("tokens held")
    check("room after unsigned release",
          z.And(inv(total,owed,paid),words(tokens,vault),owed<=vault,tokens+vault<=MAX),
          tokens+paid<=MAX)


def owner_calls(project, native):
    w, leg = parse((project/"lookup.root").read_text(encoding="ascii"),
                   current=True,withdraw_all=True)
    c = Close((project/"close_portfolio.root").read_text(encoding="ascii"))
    r = z.Function("exit_lane",z.IntSort(),z.IntSort(),z.IntSort())
    pid, slot, dex, p, to = z.Ints("program_id at_slot dex_key leaver recipient")
    owner, mint, vault = r(p,40), r(dex,8), r(dex,40)
    free, locked, flag = r(p,104), r(p,112), r(p,4)
    held, receipt = r(vault,64), r(to,64)
    d, word, roles = payment(pid,slot,dex,p,owner,to,mint,vault,val(TOKEN))
    names = ("dex","portfolio","owner","destination","mint","vault")
    require(tuple(w.meta)==names and len(d.sg)==1 and len(d.metas)==len(names)+1,
            "withdrawal account order")
    accounts = dict(zip(names,(k for k,_ in d.metas[:-1]),strict=True))
    # Bind *all* source inputs to one read function. In particular,
    # the owner's key is decoded from this portfolio, not supplied by
    # the verifier as an independent authorized principal.
    args = [(w.ix[0,1],val(d.data[0])),(w.ix[1,8],word),(w.clock,d.slot),
            (w.signed,d.sg[0]==accounts["owner"])]
    for name,k in accounts.items():
        args.extend(((w.meta[name]["key"],k),(w.meta[name]["lamports"],r(k,SOL))))
    widths = []
    for (name,offset,n),symbol in w.before.items():
        x = r(accounts[name],offset)
        widths.append(fits(x,n))
        args.append((symbol,x))
    def read(expr):
        return instance(expr,args)
    def row(i):
        return r(p,i)%256
    empty = z.And(*(row(i)==0 for i in ROWS))
    flat = z.And(*(z.Or(row(i)==0,r(p,i)/256%256==0) for i in ROWS))
    check("positions empty implies NoOpenPosition",empty,flat)
    check("SumsExact at all flat or absent rows",
          z.And(flat,read(sums_exact(w))),read(zero_balances(w)))
    # There is no successful lookup, market, product cut, or fresh
    # register constraint in the premises. A flat row may carry a gain.
    scan = []
    for base in ROWS:
        cells = [(leg.row[0],row(base)),(leg.row[1],r(p,base)/256%256)]
        cells += [(leg.row[i],r(p,base+i)) for i in (48,56,72,80,88)]
        scan.append(instance(z.And(leg.ok,z.Not(leg.look)),cells+[(w.clock,d.slot)]))
    check("generated scan skips every lookup",flat,*scan)

    # Use the list head and tail as the distinct selection of VaultCovers.
    # At a single close the selection has no tail. Positive lamports on
    # present records are the liveness consequence of Reached.
    total, owed, same = z.Ints("tail_free tail_owed tail_to_this_recipient")
    well = z.And(keys(pid,dex,p,to),words(slot,held),*widths,
            *(words(r(k,SOL)) for k in accounts.values()),
            *(z.Implies(r(k,SIZE)>0,r(k,SOL)>0) for k in (dex,p)),
            exchange(r,pid,dex),r(p,PROGRAM)==pid,r(p,SIZE)==904,
            r(p,0)==PFLO,r(p,8)==dex)
    sane = z.And(read(sums_exact(w)),flat)
    covered = z.And(0<=same,same<=total,total<=owed,free+locked+owed<=held)
    can = z.And(receive(r,dex,p,to),words(receipt),receipt+free+same<=MAX)
    common = z.And(well,sane,covered)
    submit = z.And(common,can)
    check("7 has valid inputs and is funded",submit,roles,word==MAX,
          read(z.And(*w.domain)),free<=held,receipt+free<=MAX,
          read(w.ok),read(z.And(*w.effects.values())),read(w.qty)==free)

    # The SPL transfer mutates just the two amount lanes. The generated
    # program names the other two stores. Re-read all four from the
    # overlay, which is also the input to 19 and to the next withdrawal.
    require(w.written=={FLAG,("portfolio",104,8)},"unexpected withdrawal writes")
    amount = read(w.qty)
    writes = [(accounts[name],o,read(w.after[name,o,n])) for name,o,n in sorted(w.written)]
    writes.extend(((vault,64,held-amount),(to,64,receipt+amount)))
    sent = store(r,writes)
    check("7 record and transfer poststate",submit,
          *(sent(accounts[name],o)==read(expr) for (name,o,n),expr in w.after.items()),
          sent(vault,64)+free==held,sent(to,64)==receipt+free,
          words(sent(vault,64),sent(to,64)),sent(p,4)==0,sent(p,104)==0)

    # Compare with the checked Rootbit contracts before projecting just
    # the balances. No guard of a native program is supplied as a fact.
    debit = native("withdraw_margin",p,
        dict(tag=d.data[0],request=word,signature=z.If(read(w.signed),1,0),
             dex_rent=r(dex,SOL),portfolio_rent=r(p,SOL),destination_rent=r(to,SOL),
             vault_rent=r(vault,SOL),dex_marker=r(dex,0),portfolio_marker=r(p,0),
             exchange=accounts["dex"],portfolio_dex=r(p,8),trader=r(p,40),
             quote=r(dex,8),mint=accounts["mint"],reserve=r(dex,40),
             vault_address=accounts["vault"]),
        dict(capital=free,locked=locked,initial=r(p,128),bankrupt=flag,
             vault=held,received=receipt),("authority",d.sg[0]))
    check("7 source and withdraw_margin agree",submit,
          debit.admit,debit.capital==sent(p,104),debit.bankrupt==sent(p,4),
          debit.locked==sent(p,112),debit.initial==sent(p,128),
          debit.vault==sent(vault,64),debit.received==sent(to,64))
    ask = free!=0
    step = z.And(common,z.Implies(ask,can))
    def post(k,at):
        return z.simplify(z.If(ask,sent(k,at),r(k,at)))
    batch = native("leave_batch",p,dict(amount=word,tail_due=total,same_due=same),
        dict(capital=free,locked=locked,vault=held,received=receipt,bankrupt=flag),
        ("authority",d.sg[0]))
    check("positive head of asking",z.And(step,ask),batch.admit,
          batch.capital==post(p,104),batch.locked==post(p,112),batch.bankrupt==post(p,4),
          batch.received==post(to,64),batch.vault==post(vault,64))
    keep = native("sane_history_vault",vault,
        dict(next_tokens=post(vault,64),next_sol=post(vault,SOL),next_state=post(vault,108),
             prior_written=free+locked,next_written=post(p,104)+post(p,112),included=0),
        dict(tokens=held,sol=r(vault,SOL),state=r(vault,108),selected=owed))
    check("VaultCovers supplies the whole remaining tail",step,keep.admit,
          keep.tokens==post(vault,64),keep.selected==owed,owed<=post(vault,64),
          post(vault,64)+free==held,exchange(post,pid,dex))

    # Pointwise induction for the remaining leavers. The next owner may
    # even be the previous destination. No inter-call distinctness beyond
    # the portfolio list is used. Account sizes distinguish token records.
    q, dest, k, off = z.Ints("next_portfolio next_destination watched_key watched_offset")
    tail = z.And(step,q!=p,r(q,SIZE)==904)
    check("all lanes of every unvisited or already visited portfolio",tail,
          post(q,off)==r(q,off),post(r(q,40),SOL)==r(r(q,40),SOL))
    check("exact portfolio and account frames",step,
          post(p,104)+post(p,112)==0,post(p,104)==0,
          post(p,4)==z.If(free==0,flag,0),
          z.Implies(z.And(off!=4,off!=104),post(p,off)==r(p,off)),
          z.Implies(z.And(k!=p,k!=vault,z.Or(z.Not(ask),k!=to)),post(k,off)==r(k,off)),
          z.Implies(z.Not(ask),post(k,off)==r(k,off)))
    # Split paidTo for any receiver in the remaining asking list.
    # In particular if to == dest the amount already credited is
    # included when checking capacity for the *next* transfer.
    due = z.Int("tail_to_next_destination")
    credit = z.If(z.And(ask,dest==to),free,0)
    recv = z.And(tail,keys(q,dest),receive(r,dex,q,dest),words(r(dest,64)),
                 0<=due,due<=total,r(dest,64)+credit+due<=MAX)
    check("CanReceive and exact remaining room",recv,receive(post,dex,q,dest),
          post(dest,64)==r(dest,64)+credit,post(dest,64)+due<=MAX,
          words(post(dest,64)),post(dest,SOL)==r(dest,SOL))
    # All valid token destinations are distinct from the vault. Their
    # balances fold directly over the mapped free values, even if two
    # consecutive leavers name one destination.
    hit = k==to
    cell = native("exit_history_leave",p,dict(same=z.If(hit,1,0)),
          dict(cash=free,flag=flag,vault=held,watched=r(k,64),calls=0))
    watch = z.And(step,k!=vault,r(k,SIZE)==165,words(r(k,64)))
    here = z.If(z.And(ask,hit),free,0)
    check("credit of an arbitrary recipient and exact call count",watch,
          cell.admit,cell.calls==z.If(ask,1,0),cell.cash==post(p,104),cell.flag==post(p,4),
          cell.vault==post(vault,64),cell.watched==post(k,64),post(k,64)==r(k,64)+here)
    out, funded = z.Ints("tokens_after_tail vault_after_tail")
    check("Leave.step plus suffix has the required two sums",
          z.And(watch,0<=due,due<=total,out==post(k,64)+due,
                funded+total==post(vault,64)),
          out==r(k,64)+here+due,funded+total+free==held)

    # AlwaysCanClose submits ALL even when asking would omit this
    # portfolio. The second call gets exactly the first call's poststate.
    require(c.roles==[("portfolio",("mut","owned"),904),("beneficiary",("signer","mut"),0)]
            and c.size==1 and not c.written and not c.public
            and (c.debit,c.credit,c.refs[c.authority])==
                ("portfolio","beneficiary",("portfolio",40,32))
            and set(c.bytes)=={("portfolio",o) for o in ROWS},
            "unexpected close instruction")
    x = instruction(19,d.pid,d.slot,p=p,owner=owner)
    require(len(x.sg)==1 and len(x.data)==1 and tuple(b for _,b in x.metas)==(True,True),
            "owner transaction")
    rent, refund = r(p,SOL), r(owner,SOL)
    single = z.And(well,read(sums_exact(w)),empty,free+locked<=held,
                   receive(r,dex,p,to),words(receipt),receipt+free<=MAX,rent+refund<=MAX)
    # Discharge the specialization of the preceding generic withdrawal
    # without smuggling in a condition on the caller's free balance.
    check("empty positions fund ALL with no tail",single,
          instance(submit,[(t,val(0)) for t in (total,same,owed)]))
    src, dst = (k for k,_ in x.metas)
    bind = [(c.ix[0,1],val(x.data[0])),(c.clock,x.slot)]
    bind.extend((symbol,sent(src,o)) for (_,o,n),symbol in c.before.items())
    bind.extend((symbol,sent(src,o)%256) for (_,o),symbol in c.bytes.items())
    for name,k in ((c.debit,src),(c.credit,dst)):
        bind.extend(((c.meta[name]["key"],k),(c.meta[name]["lamports"],sent(k,SOL))))
    credit_after = instance(c.credit_after,bind)
    check("generated close over the immediately preceding ALL",single,
          x.pid==d.pid,x.slot==d.slot,x.sg[0]==d.sg[0],x.sg[0]==dst,
          sent(src,SIZE)==904,sent(src,PROGRAM)==pid,
          instance(z.And(*c.domain,c.ok),bind),credit_after==refund+rent)
    close = native("close_rent",dst,
        dict(source_key=src,rent=sent(src,SOL),record_marker=sent(src,0),
             recipient=sent(src,40),capital=sent(src,104),locked=sent(src,112),
             maintenance=sent(src,120),initial=sent(src,128),
             **{"active"+str(i):sent(src,o)%256 for i,o in enumerate(ROWS)}),
        dict(refund=sent(dst,SOL)),("balances",x.sg[0]))
    transaction = native("exit_history_close",p,dict(word=word),
        dict(cash=free,tokens=receipt,vault=held,rent=rent,owner_sol=refund),
        ("signer_key",d.sg[0]))
    owner_close = native("always_can_close",p,dict(amount=word),
        dict(capital=free,received=receipt,vault=held,rent=rent,refund=refund),
        ("beneficiary",d.sg[0]))
    # Terminal close clears rent and data on its source and adds the
    # checked credit to its beneficiary. All other accounts are framed.
    def closed(key,at):
        return z.If(z.And(key==src,z.Or(at==SOL,at>=0)),0,
                    z.If(z.And(key==dst,at==SOL),credit_after,sent(key,at)))
    check("owner transaction agrees on every observed result",single,
          close.admit,transaction.admit,owner_close.admit,
          transaction.owner_sol==closed(owner,SOL),owner_close.refund==closed(owner,SOL),
          close.refund==closed(owner,SOL),closed(owner,SOL)==refund+rent,
          transaction.rent==closed(p,SOL),owner_close.rent==closed(p,SOL),closed(p,SOL)==0,
          z.Implies(z.And(0<=off,off<904),closed(p,off)==0),
          transaction.cash==sent(p,104),owner_close.capital==sent(p,104),
          transaction.vault==closed(vault,64),owner_close.vault==closed(vault,64),
          transaction.tokens==closed(to,64),owner_close.received==closed(to,64),
          closed(to,64)==receipt+free)


def verify(project,history):
    native = Native(project,history)
    specs = {}
    for label in ("sane_history","exit_history","withdraw"):
        report = json.loads((project/("current-"+label+".json")).read_bytes())
        hashes = report["source_sha256"]
        if label=="withdraw":
            require(hashes==native.hashes["7"],"withdrawal source changed")
        else:
            require(all(hashes[k]==v for k,v in native.hashes.items()),"Exit source changed")
        for spec in report["contracts"]:
            file = spec["file"]
            require(spec["verification"]["status"]=="proved" and
                    spec["verification"]["accepting_paths"],"unproved "+file)
            native.checked[file] = label,spec["sha256"]
            specs[file] = spec
    lists()
    owner_calls(project,native)
    return dict(scope=__doc__,targets=["Exit.EverybodyCanLeave","Exit.AlwaysCanClose"],
                contracts=[s for f,s in specs.items() if f in native.used],
                source_sha256=native.hashes,uses=native.used,
                history_proved=False,formal_equivalence=False)
