"""NoRugText.Tallied at a joint trade, including the second trader's cap.

For 11 and 23 execute the successful source fragments in order. Carry
their own market debt, collections, common payment and locked amounts.
Compute both bookedBy charges at the original aggregate. They need not
charge the same amounts as the payments made by the trade. Reconstruct
the selected outstanding amount from the actual pair and the untouched
part of the same distinct group, then reselect either, both or neither
trader as writers of the next entry without resetting its guarantee.

Use Reached's Sane consequences, surviving identities and the respective
StillLive and NotSmaller predicates. As in the source reports assume the
ordered distinct visits, disjoint slots, the index and signed-price cuts,
the stable lending rate and its exact quotient, the new unit conversions,
margins and available cash at each finish visit. Successful scalar guards
come from the generated fragments. No vault bound, signer exclusion or
bound on the natural tally. Other entry kinds and the done and between
constructors remain in current_sane_history. This does not encode Reached
or the full account and transaction semantics.
"""
from dataclasses import dataclass
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_affords import fragment
from current_backed import funds, sub
from current_exit_history import Native, bit, keys
from current_history_chain import Chain
from current_market_limits import occurrence
from current_sane_history import GAINS, LOCK
from current_trade_cash import destinations
from current_trading import chunk, common
from source_offer import PINS


@dataclass(frozen=True)
class Market:
    pool: object
    cross: object
    lent: object
    owed: object

    def funds(self,k):
        return funds(self.pool,self.cross,self.lent,k)

    def valid(self):
        return z.And(words(self.pool,self.cross,self.lent,self.owed),
                     z.Or(self.pool==0,self.lent==0))


class Trader:
    def __init__(self,name):
        fields = ("key","gain","entry","lock","side","units","mm",
                  "next_side","next_units","next_mm","free","move")
        for field in fields:
            setattr(self,field,z.Int(name+field))
        self.member = z.Bool(name+"chosen")

    def typed(self,b):
        prev = z.If(self.side==1,b.long,b.short)
        return z.And(keys(self.key),words(self.gain,self.entry,self.lock,self.side,
            self.units,self.mm,self.next_side,self.next_units,self.next_mm,self.free),
            self.side<=2,self.next_side<=2,
            (self.side==0)==(self.units==0),(self.next_side==0)==(self.next_units==0),
            z.Implies(self.side==0,z.And(self.lock==0,self.mm==0)),
            z.Implies(self.next_side==0,self.next_mm==0),
            z.Implies(z.Or(self.side==0,self.entry==prev),self.move==0))


class Fill(Chain):
    def __init__(self,tag,native,lines):
        self.tag,self.lines = tag,lines
        self.market,self.limit,self.status,self.long,self.short,self.others = z.Ints(
             "market cap status long_index short_index group_others")
        self.m = Market(*z.Ints("pool cross lent total"))
        self.x,self.y = Trader("buyer_"),Trader("seller_")
        # Apply Sane to all untouched group members plus BOTH writers.
        # An absent old position supplies zero gain, units and lock.
        self.tail = self.m.owed-self.x.gain-self.y.gain
        super().__init__(native,z.And(self.m.valid(),keys(self.market),
            words(self.limit,self.status,self.long,self.short,self.others),self.status<2,
            self.x.typed(self),self.y.typed(self),self.others<=self.tail,
            z.Distinct(self.market,self.x.key,self.y.key)))

    def block(self,name,p,summary,*checks):
        # Only entry fragments have a success premise. Prove each
        # native observation admits its inputs, including Tallied.
        require(not p.flags,"unexpected flag cut")
        previous = self.facts[:]
        self.facts.append(p.ok)
        self.cut(str(self.tag)+" "+name,summary,*checks)
        self.facts = [*previous,summary]

    def old_keys(self,i):
        if self.tag==11:
            return "step_read_"+str(28+7*i),"step_read_"+str(31+7*i)
        return 52+7*i,55+7*i

    def book(self,i,m,h):
        n = 52*i
        prior,held = self.old_keys(i)
        rise,fall = least(MAX,sub(h.move,0)),least(MAX,sub(0,h.move))
        market = (("step_read_6","step_read_7","step_read_9","step_read_8")
                  if i==0 else (128,126,129,114))
        # Contiguous booking plus both transfers into the market.
        p = fragment(chunk(self.lines,103+n,112),{
            **dict(zip(market,(m.pool,m.cross,m.lent,m.owed),strict=True)),
            prior:h.gain,held:h.lock,85+n:rise,101+n:fall})
        b = self.run("trade_booking",h.key,dict(won=least(rise,MAX-m.owed),lost=fall),
               dict(locked=h.lock,unpaid=h.gain,debt=0))
        pots = self.run("trade_cash_loss",self.market,
               dict(loss=p[110+n],repaid=p[116+n]+p[125+n]),
               dict(pool=m.pool,insurance=m.cross,locked=h.lock,debt=0))
        out = Market(pots.pool,pots.insurance,self.let(p[129+n]),self.let(p[114+n]))
        # Audit uses the pre-entry total for BOTH participants. The
        # seller's machine cap uses calc114, the previous booking.
        signed = h.gain+least(rise,MAX-self.m.owed)-fall
        loss = sub(0,signed)
        summary = z.And(out.valid(),words(b.locked,b.unpaid,b.debt,loss,sub(signed,0)),
            b.locked==sub(h.lock,loss),b.debt==sub(loss,h.lock),
            b.unpaid==sub(h.gain+least(rise,MAX-m.owed)-fall,0),
            out.owed==m.owed-h.gain+b.unpaid,out.cross+out.lent==m.cross+m.lent,
            out.funds(self.limit)>=m.funds(self.limit))
        self.block("sequential booking "+str(i),p,summary,
            p[110+n]==loss,b.locked==p[121+n],b.unpaid==p[122+n],b.debt==p[123+n],
            b.locked==pots.locked,b.debt==pots.debt,out.pool==p[128+n],out.cross==p[126+n])
        return out,b,signed

    def pay(self,m,x,y):
        start = self.lines.index(f"require calc122 <= {MAX} - calc174 else 34")
        body = self.lines[start:start+43]+chunk(self.lines,195,80)
        body = occurrence(body,"u128(calc186) * u128(calc1) / u128(10000)","u128(cap)")
        active = bit(self.status==0)
        p = fragment(body,{122:x.unpaid,174:y.unpaid,121:x.locked,173:y.locked,
             4:active,166:m.owed,180:m.pool,178:m.cross,181:m.lent,"cap":self.limit})
        cash = m.funds(self.limit)
        r = self.run("trade_joint_gains",self.market,dict(active=active,funds=cash),
             dict(left_cash=x.locked,right_cash=y.locked,left_gain=x.unpaid,
                  right_gain=y.unpaid,owed=m.owed))
        a,b = x.unpaid-r.left_gain,y.unpaid-r.right_gain
        t = self.run("trade_cash_gains",self.market,dict(left_paid=a,right_paid=b),
            dict(pool=m.pool,insurance=m.cross,left_lock=x.locked,right_lock=y.locked))
        g = self.run("gain_funds",self.market,dict(claim=x.unpaid+y.unpaid,paid=a+b),
             dict(funds=cash,outstanding=m.owed))
        end = Market(t.pool,t.insurance,self.let(p[206]),r.owed)
        available = end.funds(self.limit)
        summary = z.And(end.valid(),words(r.left_cash,r.right_cash,r.left_gain,r.right_gain),
            r.left_cash>=x.locked,r.right_cash>=y.locked,
            r.left_cash<=x.locked+x.unpaid,r.right_cash<=y.locked+y.unpaid,
            end.owed==self.tail+r.left_gain+r.right_gain,
            end.cross+end.lent==self.m.cross+self.m.lent,
            z.Or(available>=self.m.funds(self.limit),end.owed<=available))
        self.block("joint payment and actual stored funds",p,summary,
             p[186]==least(MAX,self.m.cross+self.m.lent),p[194]==cash,p[198]==a+b,
             r.left_cash==p[211],r.right_cash==p[212],
             r.left_gain==p[213],r.right_gain==p[214],
             r.left_cash==t.left_lock,r.right_cash==t.right_lock,
             end.owed==p[203],end.cross==p[202],end.pool==p[205],
             g.outstanding==end.owed,g.funds==available)
        return end,r

    def finish(self,i,h,signed,money,gain):
        _,held = self.old_keys(i)
        n = 40*i
        k = 403+5*i
        p = fragment(chunk(self.lines,420+n,16)+chunk(self.lines,455+n,18),{
            "step_read_0":self.long,"step_read_3":self.short,
            k:z.If(h.next_side==1,h.next_units,0),k+1:z.If(h.next_side==2,h.next_units,0),
            held:h.lock,211+i:money,443+n:h.next_mm})
        entry,keep = p[422+n],p[457+n]
        top = self.run("trade_top_up",h.key,dict(margin=h.next_mm),
            dict(capital=h.free,locked=keep,unpaid=gain))
        present = z.Or(h.next_units!=0,top.unpaid!=0)
        charge = self.run("booked_position",h.key,
            dict(old_entry=h.entry,new_entry=entry,present=bit(present),
                 gain=sub(signed,0),deficit=sub(0,signed)),
            dict(prior=h.gain,unpaid=top.unpaid,booked=0,paid=0,lost=0,lock_loss=0))
        by = z.If(z.And(present,h.entry==entry),h.gain,signed)
        debit = charge.paid+charge.lost
        floor = z.Int("floor_"+str(i))
        # Sane's unique market lookup makes NotSmaller this condition.
        same = z.And(h.side!=0,h.side==h.next_side,h.units<=h.next_units,
                     0<=floor,floor<=h.mm,floor<=h.next_mm)
        old,new = least(h.lock,floor),least(top.locked,floor)
        summary = z.And(top.unpaid==gain,words(top.locked,debit,charge.lock_loss),
             h.gain<=top.unpaid+debit,z.Implies(same,old<=new+charge.lock_loss))
        self.block("finished row and bookedBy "+str(i),p,summary,
            entry==z.If(h.next_side==1,self.long,z.If(h.next_side==2,self.short,0)),
            keep==least(sub(h.lock,sub(0,signed)),h.next_mm),
            z.Implies(z.Not(present),z.And(top.unpaid==0,top.locked==0)),
            charge.paid==sub(sub(by,0),top.unpaid),charge.lost==sub(h.gain,sub(by,0)),
            charge.lock_loss==sub(0,by))
        self.extend(LOCK+str(i),h.key,old,new,charge.lock_loss,same)
        return top.unpaid,debit

    def extend(self,label,key,before,after,cost,keep):
        # The prefix can contain all other kinds of Tallied entries.
        # Read both native representations of the same incoming state.
        init,gone,last,rest = z.Ints(" ".join(label+"_"+f for f in
                                            ("initial","gone","last","rest")))
        watching = z.And(keep,words(init),gone>=0,init<=before+gone)
        residual = sub(init,gone)
        a = self.run("booked_tally",key,dict(initial=init,charge=least(cost,MAX)),
                dict(spent=least(gone,MAX),remaining=residual),when=watching)
        b = self.run("tallied",key,dict(spent=least(cost,MAX),after=after),
                dict(kept=residual,present=before),when=watching)
        suffix = z.And(rest>=0,words(last),after<=last+rest)
        n = gone+cost
        self.cut(str(self.tag)+" "+label+" entry between arbitrary prefix and suffix",
            z.Implies(watching,z.And(a.spent==least(n,MAX),
                b.present==after,b.kept==a.remaining,a.remaining==sub(init,n),
                a.remaining<=after,init<=after+n,
                z.Implies(suffix,z.And(before<=last+cost+rest,init<=last+n+rest)))))
        return watching,init,n,a.remaining

    def execute(self):
        m,x,s = self.book(0,self.m,self.x)
        m,y,t = self.book(1,m,self.y)
        end,r = self.pay(m,x,y)
        a,ca = self.finish(0,self.x,s,r.left_cash,r.left_gain)
        b,cb = self.finish(1,self.y,t,r.right_cash,r.right_gain)
        def picked(u,v):
            return z.If(self.x.member,u,0)+z.If(self.y.member,v,0)
        amount = self.others+picked(self.x.gain,self.y.gain)
        selected = self.run("reached_subset",self.market,
              dict(untouched=self.others,touched=a+b,included=picked(a,b),next_limit=end.owed),
              dict(limit=self.m.owed,part=self.x.gain+self.y.gain,selected=amount))
        # A finite superset may have any amount outside the selection.
        # Keep excess accounting capacity separate from actual gains.
        extra = z.FreshInt("remaining_unwatched")
        self.facts.append(z.And(extra>=0,extra<=self.tail-self.others))
        carried = self.run("history_members",self.market,
              dict(removed=self.x.gain+self.y.gain,added=a+b,
                   pick_old=picked(self.x.gain,self.y.gain),pick_new=picked(a,b),
                   next_limit=end.owed),
              dict(limit=self.m.owed,total=self.x.gain+self.y.gain+self.others+extra,
                   selected=amount))
        charge = picked(ca,cb)
        old = least(self.m.funds(self.limit),amount)
        new = least(end.funds(self.limit),carried.selected)
        self.cut(str(self.tag)+" "+GAINS+" group from the two finished stores",
            carried.selected==selected.selected,carried.total==a+b+self.others+extra,
            carried.total<=carried.limit,carried.limit==end.owed,
            selected.selected==self.others+picked(a,b),selected.limit==end.owed,
            selected.selected<=end.owed,words(old,new),charge>=0,old<=new+charge)
        ticket = self.extend(GAINS,self.market,old,new,charge,z.BoolVal(True))
        self.reselect(a,b,end,new,ticket)
        require(not self.guards and not self.defs,"unfinished NoRug handoff")
        return self.steps

    def reselect(self,a,b,end,backed,ticket):
        # Re-partition the same group at the next writer set. Indices
        # 0 and 1 keep the just-written rows. 2 and 3 are any distinct
        # outsiders in the unchanged part, zero if the slot is unused.
        # Keep the same membership for a returning trader, including
        # either permutation of the two roles.
        i,j,u,v = z.Ints("next_first next_second outsider_a outsider_b")
        amounts = [a,b,u,v]
        members = [self.x.member,self.y.member,*z.Bools("selected_a selected_b")]
        credited = [z.If(k,x,0) for x,k in zip(amounts,members,strict=True)]
        def read(at,col):
            return z.Sum(*(z.If(at==k,x,0) for k,x in enumerate(col)))
        def pick(col):
            return read(i,col)+read(j,col)
        extra = credited[2]+credited[3]
        distinct = z.And(0<=i,i<4,0<=j,j<4,i!=j)
        tail = z.And(words(u,v),extra<=self.others,
            self.others-extra<=self.tail-u-v)
        outside = self.others-extra+sum(credited)-pick(credited)
        next_amount = outside+pick(credited)
        next_start = least(end.funds(self.limit),next_amount)
        active,initial,n,remaining = ticket
        prove(str(self.tag)+" Tallied next writer reads the post-trade group",
            z.And(*self.facts,tail,distinct,active),
            z.And(words(outside),outside+pick(amounts)<=end.owed,
               next_start==backed,remaining<=next_start,initial<=next_start+n),
            timeout_ms=60_000)


def verify(project,history):
    native = Native(project,history)
    reports = {}
    specs = {}
    for label in ("equity","trade_cash","lending","booked","reached","no_rug","sane_history","history_path"):
        report = json.loads((project/("current-"+label+".json")).read_bytes())
        reports[label] = report
        items = (report["contracts"] if label!="equity" else
            [s for v in report["selectors"].values() for s in v["contracts"]])
        for spec in items:
            file = spec["file"]
            require(spec["verification"]["status"]=="proved" and
                    spec["verification"]["accepting_paths"],"NoRug relation "+file)
            native.checked[file] = label,spec["sha256"]
            specs[file] = spec
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    selectors,bindings = {},{}
    for tag in (11,23):
        key = str(tag)
        item = history["selectors"][key]
        raw = (project/inventory[key]["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(digest==item["source_sha256"]==PINS[tag][1],"NoRug fill input "+key)
        for label in ("reached","sane_history","no_rug"):
            require(reports[label]["source_sha256"][key]==digest,"NoRug stale "+label)
        for label in ("equity","trade_cash"):
            require(reports[label]["selectors"][key]["source_sha256"]==digest,"NoRug stale "+label)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in raw.decode("ascii").splitlines()]
        shared = common(tag,lines)
        destinations(tag,lines,shared,item)
        for i,role in enumerate(("bid","ask")):
            n = 422+40*i if tag==11 else 544+16*i
            require(f"store64(tail({role}), step_tail_{i} + 56, calc{n})" in lines,"entryK store")
            if tag==23:
                x,y = ((451,491) if not i else (491,451))
                require(chunk(lines,n,6)[1:]==["if calc48 == 1",f"calc{n} = calc{x}",
                     "else",f"calc{n} = calc{y}","end"],"post index orientation")
        for name,n in (("totalPosPnl",203),("insFronted",206)):
            require(f"market.{name} = calc{n}" in shared,"post market "+name)
        calls = Fill(tag,native,shared).execute()
        selectors[key] = dict(source_sha256=digest,ordered_calls=calls)
        bindings[key] = digest
    from current_history_induction import verify as check_induction
    induction = check_induction(project, history, native)
    return dict(contracts=[specs[file] for file in native.used],scope=__doc__,induction=induction,
        targets=[LOCK,GAINS],selectors=selectors,source_sha256=bindings,uses=native.used,
        history_proved=False,formal_equivalence=False)
