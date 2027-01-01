"""NoRugText.LockStays for the surviving leg on the generated callbacks.

Use the source models for decoded rows, stable lookups, sane unique legs
and their margin and index arithmetic. At settlement the negative part
of bookedBy is the net loss after the previous unpaid gain. A price win
and a price loss are mutually exclusive. No index change contributes no
loss. A closure, reduction or change of side ends the watched interval.
Surviving positions have cached margin at least the chosen floor.
Only the action on one position and the conditional induction are proved.
"""
from backing_invariants import MAX, least, prove, require, words
from rootbit_observations import observations
import z3 as z


def clipped(project,label,domain,lock,loss,margin,post):
    protected = least(lock,margin)
    used = least(lock,loss)
    prove(label,domain,z.And(words(loss,post),post==least(lock-used,margin),
                             protected<=post+loss))
    return observations(project,"lock_floor",4,
        {"balances.key":z.IntVal(0),"loss":loss,"margin":margin,
         "balances.protected":protected,"balances.locked":lock,"balances.used":z.IntVal(0)},
        {"balances.locked":post,"balances.protected":protected,"balances.used":used},
        None,domain,"NoRugText.LockStays "+label)


def booked_by(prior,owed,rise,fall):
    # On a surviving position the new settled index is the current
    # index. If it already matched, both signed deltas are zero.
    # Portfolio.resultOf clips positive gains at the aggregate headroom.
    entry,index,raw = z.Ints("old_index market_index raw_result")
    cap = MAX-z.If(owed>=prior,owed,prior)
    value = z.If(raw < -MAX,-MAX,least(raw,cap))
    booked = z.If(entry==index,prior,prior+value)
    loss = z.If(booked<0,-booked,0)
    bounds = z.And(words(entry,index,prior,owed),prior<=owed,
                   z.Implies(entry==index,raw==0),
                   rise==least(MAX,z.If(raw>0,raw,0)),
                   fall==least(MAX,z.If(raw<0,-raw,0)))
    prove("Lock bookedBy including an unchanged index",bounds,z.And(
        words(rise,fall,loss),z.Or(rise==0,fall==0),
        booked==prior+least(rise,cap)-fall,loss==z.If(fall>prior,fall-prior,0)))
    return bounds,loss


def trades(project,tag,shared,i):
    from current_trading import block,chunk
    held = ("step_read_31","step_read_38")[i] if tag==11 else (55,62)[i]
    gain = ("step_read_28","step_read_35")[i] if tag==11 else (52,59)[i]
    d,off = 52*i,40*i
    owed,prior,lock,won,lost,mm,paid = z.Ints("owed prior lock won lost mm paid")
    b = block(chunk(shared,103+d,50)+chunk(shared,121+d,18),
              {("step_read_8" if i==0 else 114):owed,gain:prior,held:lock,
               85+d:won,101+d:lost})
    # gained cash includes the payment of this leg only. BothGainsOrNone
    # proves the exact payment per leg. Allow any fraction of it here.
    money = b[121+d]+paid
    p = block(chunk(shared,455+off,18),{held:lock,211+i:money,443+off:mm})
    source,loss = booked_by(prior,owed,won,lost)
    domain = z.And(source,words(lock,mm,paid,money),paid<=b[122+d])
    label = "trade "+str(tag)+" side "+str(i)
    prove("Lock net loss "+label,domain,z.And(b.ok,p.ok,
          z.Implies(loss>0,paid==0),b[121+d]+least(lock,loss)==lock))
    kept = p[457+off]
    # The stored clipped lock is the input of the final top-up.
    return clipped(project,label,domain,lock,loss,mm,kept)


def walk(project,lines,tag,contracts):
    from current_walk_cash import section
    from source_walk_close import Fragment
    lost,rise,mm,lock,prior,owed = z.Ints("fall rise mm lock prior owed")
    shifted = [""]+[line.replace("look_","") for line in lines]
    p = Fragment(shifted[216:282]+shifted[308:332]+section(lines,127,129),
                 {4:prior,5:lock,34:owed,49:rise,65:lost,109:mm})
    require(not p.stale and not p.flags,"unexpected loss guard")
    source,loss = booked_by(prior,owed,rise,lost)
    domain = z.And(source,words(lock,mm))
    prove("Lock walk booking "+str(tag),domain,z.And(
          p.ok,p[74]==loss,p[76]==least(loss,lock),p[128]<=mm))
    free,spare,pool,cross,lent = z.Ints("free spare pool cross lent")
    avail = spare if tag==10 else z.IntVal(0)
    top = Fragment(section(lines,166,183),{88:p[88],128:p[128],109:mm,
        154:cross,157:pool,158:lent,"free":free,"spare":avail})
    funded = z.And(domain,words(free,spare,pool,cross,lent),top.ok)
    prove("Lock second visit from same row "+str(tag),funded,z.And(
          top[182]>=p[128],top[182]<=mm,least(lock,mm)<=top[182]+loss))
    if tag==12:
        from current_walk import writes
        start,dest = writes(shifted)
        # Carry the exact unpaid debt and post-payment pots straight
        # into the liquidation body. Both closure choices are covered.
        args = {i:z.Int("risk_"+str(i)) for i in
                (1,2,7,11,12,13,18,25,28,31,37,39,40,41,126,159,215,248,"spare","walk_slot")}
        args.update({23:z.If(args[7]==0,1,0),109:mm,
                     **{i:top[i] for i in (170,172,173,174,175,182)}})
        close = Fragment(shifted[1466:1609]+shifted[1623:start],args)
        ok = z.And(funded,words(*args.values()),args[215]<=1,close.ok,*close.stale)
        buffer,remaining = args[40],close[dest["buffer"]]
        shortfall = z.If(loss>lock,loss-lock,0)
        prove("12 price risk from booked loss to buffer store",ok,z.And(
              p[88]==shortfall,top[175]<=shortfall,buffer-remaining<=top[175]))
        contracts.append(observations(project,"price_risk",2,
            {"balances.key":z.IntVal(0),"balances.locked":lock,"balances.buffer":buffer,
             "loss":loss,"missing":top[175],"remaining":remaining},
            {"balances.locked":lock,"balances.buffer":remaining},None,ok,
            "Headline.BankruptcyBufferPaysOnlyPriceRisk"))
    return clipped(project,"walk "+str(tag),domain,lock,loss,mm,p[128])


def induction():
    # Time, unchanged legs and top-ups cannot lower the lock. The local
    # implication composes with top-ups before stepping over the suffix.
    first,old,kept,post,mm,floor,gone,loss = z.Ints("first old kept post mm floor gone loss")
    initial = least(first,floor)
    def inv(x,n):
        return z.And(n>=0,initial<=least(x,floor)+n)
    dom = z.And(words(first,old,kept,post,mm,loss),floor>=0)
    prove("Lock Tallied.done",dom,inv(first,0))
    prove("Lock Tallied.between and top-ups",z.And(dom,inv(old,gone),post>=old),inv(post,gone))
    prove("Lock Tallied.entry",z.And(dom,inv(old,gone),floor<=mm,
          least(old,mm)<=kept+loss,kept<=post),
          z.And(inv(post,gone+loss),initial<=post+gone+loss))


def verify(project,history):
    from hashlib import sha256
    import json
    from current_trading import common
    from current_takeover import cash
    import re
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    contracts,refs = [],{}
    # Clearing a selected row (13, 17), account closure (19, 27) and
    # erasure on 10/12 end the interval. Unselected rows retain their
    # locks, as do the header-only withdrawals and matcher writes.
    for tag in (10,11,12,15,23):
        key = str(tag)
        raw = (project/rows[key]["output"]).read_bytes()
        refs[key] = sha256(raw).hexdigest()
        require(refs[key]==history["selectors"][key]["source_sha256"],"Lock source "+key)
        lines = [s.strip() for s in raw.decode("ascii").splitlines()]
        if tag in (10,12):
            contracts.append(walk(project,lines,tag,contracts))
        elif tag==15:
            clean = [re.sub(r" else (103|107|108)$"," else 34",s)
                     .replace("step_fn2_", "").replace("step_", "") for s in lines]
            # Only the taker can retain or increase its basis. The
            # losing side gives up strictly positive units (positions).
            cash(project,clean,watch=contracts)
        else:
            shared = common(tag,[s.replace("step_fn2_calc","calc") for s in lines])
            contracts.extend(trades(project,tag,shared,i) for i in (0,1))
    require(len(contracts)==8,"missing lock proof")
    induction()
    return dict(contracts=contracts,source_sha256=refs,targets=["NoRugText.LockStays","Headline.BankruptcyBufferPaysOnlyPriceRisk"],
                scope=__doc__,history_proved=False,formal_equivalence=False)
