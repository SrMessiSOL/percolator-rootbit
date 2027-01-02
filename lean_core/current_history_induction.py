"""A common heldIn and Tallied step for generated calls 11, 15 and 23.

One direction, two physical participants and one membership mask drive
all four market columns, bookedBy on both rows, the two lock charges,
funding and the buffer. The selected group may omit either participant.
Takeover debits the loser's lock BEFORE the two bookings. Its positive
raw debit excludes that position from NotSmaller, without excluding an
existing position on the taker's side.

Conditional on the decoded successful fill, stable lookups, ordered
visits and frames, the conversion and margin cuts of current_market_limits,
the price and storage cuts of current_offer_index, and the ceiling and
cash cuts of current_tallied_chain. The prefix contains arbitrary other
entries. This proves the joint projection for an enabled fill, not a
simulation from EntryStep or preservation of the remaining Sane clauses.
"""
from hashlib import sha256
import json
import re

import z3 as z

from backing_invariants import MAX, least, mutation, prove, require, words
from current_affords import fragment
from current_count_trade import pair_counts
from current_exit_history import Native, Z, bit
from current_sane_history import BUFFER, GAINS, LOCK
from current_tallied_chain import Fill
from current_trading import chunk, common
from source_offer import PINS, shape


LANES = ("longs", "shorts", "legs", "owed")


def normalise_takeover(lines):
    # Alpha-rename the two booking and payment blocks, the two index
    # choices and both clips. Register offsets differ across these blocks.
    def operand(match):
        n = int(match[1])
        if n in (190,193,197,200):
            n -= 138
        elif 244 <= n <= 373:
            n -= 159
        elif n in (542,543,547,548):
            n -= 139
        elif 555 <= n <= 633:
            n -= 135
        return "calc"+str(n)
    blocks = [*lines[1734:1846],*lines[1913:2148]]
    for i in (0,1):
        blocks.extend(chunk(lines,555+40*i,16))
        blocks.extend(chunk(lines,590+40*i,18))
    return [re.sub(r"\bcalc(\d+)\b",operand,line) for line in blocks]


def weights(side,units):
    return z.If(side==1,units,Z),z.If(side==2,units,Z),bit(side!=0)


def field(values):
    return dict(zip(LANES,values,strict=True))


def mask(who,amount):
    return z.If(who.member,amount,Z)


def takeover_cash(native,lines):
    # Both final allocations use the surviving lock and the cash
    # remaining after release and fee. Match the actual top-up formulas
    # used by Fill.finish, separately for each physical destination.
    cash,mm,kept,gain = z.Ints("available margin clipped unpaid")
    domain = z.And(words(cash,mm,kept,gain),kept<=mm)
    t = native("trade_top_up",Z,dict(margin=mm),
               dict(capital=cash,locked=kept,unpaid=gain))
    for i,(start,a,b,c,cap,lock) in enumerate((
        (3384,652,654,711,721,723),(3354,668,670,695,715,717))):
        p = fragment(lines[start:start+18]+lines[start+24:start+30],{a:mm,b:kept,c:cash})
        prove("15 same cash and lock at finish "+str(i),domain,z.And(
            t.admit,p.ok,t.capital==p[cap],t.locked==p[lock],t.unpaid==gain))


class Joint(Fill):
    def __init__(self,tag,native,code):
        self.code = code
        super().__init__(tag,native,normalise_takeover(code) if tag==15 else common(tag,code))
        # Remove the independent next-side, next-basis and next-margin
        # inputs of the original projection. Reconstruct the first two
        # from the emitted arithmetic before using the cached-margin cut.
        slots = [(v,Z) for h in (self.x,self.y) for v in (h.next_side,h.next_units,h.next_mm)]
        self.facts = [z.substitute(d,*slots) for d in self.facts]
        self.direction = z.Bool("taker_buys")

    def counts(self):
        tag = self.tag
        shift,offset,keys = {
            11:(0,0,("step_fn0_calc5","step_fn0_calc8","step_fn1_calc5","step_fn1_calc8")),
            15:(159,139,(187,188,194,195)),
            23:(29,29,(49,50,56,57))}[tag]
        x,y = self.x,self.y
        bl,bs,_ = weights(x.side,x.units)
        sl,ss,_ = weights(y.side,y.units)
        old = pair_counts(bl,bs,sl,ss)
        al,dl,ash,dsh = z.Ints("issue_long retire_long issue_short retire_short")
        market = z.Ints("market_long market_short market_legs")
        self.incoming = (*market,self.m.owed)
        self.facts.append(z.And(words(*market,al,dl,ash,dsh),
            *(m>=n for m,n in zip(market,old,strict=True)),
            dl<=sl,dsh<=bs,z.Or(al==0,dsh==bs),z.Or(ash==0,dl==sl)))
        if tag==15:
            # The buyer is the taker on a long, the seller on a short.
            # Use the positive converted debit, not a post-state test.
            self.facts.append(z.If(self.direction,
                z.And(dl>0,ash==0,bs==0),z.And(dsh>0,al==0,sl==0)))
        body = [s for n,size in ((76+shift,12),(234+shift,8),(254+shift,8),
                                 (398+offset,84)) for s in chunk(self.code,n,size)]
        p = fragment(body,{**dict(zip(keys,(bl,bs,sl,ss),strict=True)),
            227+shift:al,231+shift:dl,247+shift:ash,251+shift:dsh,
            "step_read_2":market[0],"step_read_5":market[1],"step_read_10":market[2]})
        fresh = []
        for i,h in enumerate((x,y)):
            n = 403+offset+5*i
            l,s = p[n],p[n+1]
            h.next_units = self.let(l+s)
            h.next_side = self.let(z.If(l!=0,1,z.If(s!=0,2,0)))
            fresh.append(weights(h.next_side,h.next_units))
        new = tuple(a+b for a,b in zip(*fresh,strict=True))
        self.outgoing = tuple(self.let(v) for v in (p[235+shift],p[255+shift],p[414+offset]))
        names = ("long","short","count")
        def lanes(prefix,values):
            return {prefix+k:v for k,v in zip(names,values,strict=True)}
        ctrl = self.run("count_trade",self.market,lanes("next_",new),
                        {**lanes("market_",market),**lanes("pair_",old)})
        post = [words(*self.outgoing)]
        for i,h in enumerate((x,y)):
            n = 403+offset+5*i
            post.extend([words(h.next_side,h.next_units),h.next_side<=2,
                (h.next_side==0)==(h.next_units==0),
                fresh[i][0]==p[n],fresh[i][1]==p[n+1]])
        for k,first,a,last,b in zip(names,market,old,self.outgoing,new,strict=True):
            post.extend([getattr(ctrl,"market_"+k)==last,getattr(ctrl,"pair_"+k)==b,
                         first-a==last-b])
        if tag==15:
            post.append(z.If(self.direction,y.next_units<y.units,x.next_units<x.units))
        self.block("raw counters at both stored positions",p,z.And(*post))
        for h in (x,y):
            self.facts.append(z.And(words(h.next_mm),z.Implies(h.next_units==0,h.next_mm==0)))

    def fee(self):
        # The second physical account (loser) can never keep its basis.
        # Check both possible orderings of the common accounting blocks.
        t = self.direction
        x,y = self.x,self.y
        tx,ty = x.lock,y.lock
        taker,loser = z.If(t,tx,ty),z.If(t,ty,tx)
        nominal,share = z.Ints("nominal proportional_cap")
        self.facts.append(z.And(words(nominal,share),share<=loser))
        c = self.code
        p = fragment(c[1441:1453]+c[1499:1505]+c[1541:1547],{
            175:nominal,181:share,"step_read_41":loser,"step_read_34":taker,186:bit(t)})
        x.lock,y.lock = self.let(p[193]),self.let(p[200])
        self.block("fee cannot charge a NotSmaller lock",p,z.And(
            words(x.lock,y.lock),x.lock+y.lock+least(nominal,share)==tx+ty,
            z.Implies(x.units<=x.next_units,x.lock==tx),
            z.Implies(y.units<=y.next_units,y.lock==ty),
            z.If(t,x.lock==tx,y.lock==ty)))

    def reselect(self,a,b,end,backed,ticket):
        # The gain equality is consumed by the next writer proof in
        # Fill. Check *the same* two participants and selected flags
        # against the raw counters and the two booked amounts.
        super().reselect(a,b,end,backed,ticket)
        x,y = self.x,self.y
        before = [(*weights(h.side,h.units),h.gain) for h in (x,y)]
        after = [(*weights(h.next_side,h.next_units),v) for h,v in ((x,a),(y,b))]
        watched = [*z.Ints("watched_long watched_short watched_legs"),self.others]
        rest = z.Ints("rest_long rest_short rest_legs rest_gain")
        limits = (*self.outgoing,end.owed)
        self.facts.append(z.And(*(z.And(w>=0,r>=0,w+r+u+v<=m) for w,r,u,v,m
            in zip(watched,rest,*before,self.incoming,strict=True))))
        row = field(watched)
        for h,gain in ((x,a),(y,b)):
            s = self.run("sane_history_step",self.market,
                         dict(chosen=bit(h.member),side=h.next_side,units=h.next_units,gain=gain),row)
            row = vars(s)
        goals = []
        for k,w,r,u,v,g,h,l,m in zip(LANES,watched,rest,*before,*after,self.incoming,limits,strict=True):
            prior,kept = mask(x,u)+mask(y,v),mask(x,g)+mask(y,h)
            zt = self.run("history_members",self.market,
                dict(removed=u+v,added=g+h,pick_old=prior,pick_new=kept,next_limit=m),
                dict(limit=l,total=w+r+u+v,selected=w+prior))
            goals.extend([zt.limit==m,zt.selected==row[k],row[k]==w+kept,
                          zt.total==w+r+g+h,row[k]<=zt.total,zt.total<=m,
                          m-zt.total==l-(w+r+u+v)])
        active,initial,spent,remaining = ticket
        amount = least(end.funds(self.limit),row["owed"])
        goals.extend([amount==backed,z.Implies(active,z.And(
            remaining<=amount,initial<=amount+spent))])
        self.cut(str(self.tag)+" one heldIn selection and paid + lost",*goals)
        # The buffer word is framed on all three handlers. A fall in
        # activeLegs by itself cannot charge the BankruptcyBuffer tally.
        bank,floor = z.Ints("buffer_minimum_balance natural_floor")
        protected = least(bank,floor)
        self.facts.append(z.And(words(bank),floor>=0))
        zt = self.run("buffer_floor",self.market,dict(floor=least(floor,MAX),
            next_buffer=bank,next_legs=limits[2]),dict(buffer=bank,legs=self.incoming[2],
                                                       protected=protected,paid=0))
        self.cut(str(self.tag)+" count update on framed buffer",
                 zt.legs==limits[2],zt.buffer==bank,zt.paid==0)
        self.extend(BUFFER,self.market,protected,least(zt.buffer,floor),zt.paid,z.BoolVal(True))

    def execute(self):
        self.counts()
        if self.tag==15:
            self.fee()
        return super().execute()


def controls(native):
    # Start with the empty selection. A selected writer who leaves a
    # flat claim has a nonzero contribution in exactly one lane.
    base = native("sane_history_step",Z,dict(chosen=0,side=0,units=0,gain=0),
                  dict.fromkeys(LANES,Z))
    prove("History empty heldIn",z.BoolVal(True),z.And(
        base.admit,*(getattr(base,k)==0 for k in LANES)))
    gain = z.Int("flat_gain")
    good = native("sane_history_step",Z,dict(chosen=1,side=0,units=0,gain=gain),
                  dict.fromkeys(LANES,Z))
    wrong = native("sane_history_step",Z,dict(chosen=0,side=0,units=0,gain=gain),
                   dict.fromkeys(LANES,Z))
    mutation("dropping the selected flat gain",z.And(words(gain),gain>0,good.admit),
             wrong.owed==good.owed,z.And(wrong.admit,wrong.legs==good.legs))
    # A new prefix cannot reset the original protection after a loss.
    init,cost = z.Ints("initial debit")
    first = native("booked_tally",Z,dict(initial=init,charge=cost),dict(spent=0,remaining=init))
    reset = native("booked_tally",Z,dict(initial=init,charge=0),dict(spent=0,remaining=init))
    mutation("resetting spent at writer change",z.And(words(init,cost),0<cost,cost<init,
             first.admit),reset.remaining==first.remaining,reset.admit)


def verify(project,history,prior):
    native = Native(project,history)
    native.checked.update(prior.checked)
    counts = json.loads((project/"current-count_trade.json").read_bytes())
    buffer = json.loads((project/"current-tallied.json").read_bytes())
    for label,report in (("count_trade",counts),("tallied",buffer)):
        for spec in report["contracts"]:
            require(spec["verification"]["status"]=="proved" and spec["verification"]["accepting_paths"],
                    "missing joint contract "+spec["file"])
            native.checked[spec["file"]] = label,spec["sha256"]
    controls(native)
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    results = {}
    for tag in (11,15,23):
        k = str(tag)
        frame = history["selectors"][k]
        raw = (project/inventory[k]["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(digest==frame["source_sha256"]==counts["selectors"][k]["source_sha256"]
                ==buffer["source_sha256"][k]==PINS[tag][1],"history source "+k)
        require(all(hi<=392 or lo>=400 for _,lo,hi in frame["market_write_ranges"]),
                "unexpected buffer write "+k)
        source = raw.decode("ascii")
        shape(tag,source)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        if tag==15:
            takeover_cash(native,lines)
        calls = Joint(tag,native,lines).execute()
        results[k] = dict(source_sha256=digest,ordered_calls=calls)
    return dict(scope=__doc__,selectors=results,held_in=list(LANES),uses=native.used,
                tallied=[LOCK,GAINS,BUFFER],history_proved=False,formal_equivalence=False)
