"""Loaded-state witnesses for the PromisesNV clauses of TradeOp11 and
TradeOp23, plus the three additional TakeoverText.PromisesNV situations.

Run the complete pinned source bodies on concrete nonempty books. Assume
the fixed authorized ABI, valid accounts, local transaction setup and
Sane. Use a closed example ledger with the stated portfolios and markets,
fund the vault up to their total recorded money, and assume an otherwise
valid vault. For 23 specialize MatcherAnswers to a deterministic return
with the indicated answer, preserving all other accounts and the context
size. These are source-model cases. They do not witness Lean's Chain,
CPI relations, or execution of the ELF.
"""
from hashlib import sha256
import json

import z3 as z
from backing_invariants import MAX, prove, require
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_offer_witness import (
    Q, MARK, PRICE, MM, IM, FEE, DIFF, initial, record, portfolio, position,
    native, trade_input, parse, Source,
)
from current_pieces import cash
from source_offer import PINS

TARGETS = {11:"TradeOp11.PromisesNV",23:"TradeOp23.PromisesNV",15:"TakeoverText.PromisesNV"}
TRUE = z.BoolVal(True)


def extra(state,role,row,market,side,gain=0):
    offset = 136+row*96
    require(state[role,offset]==0,"occupied row")
    data = position(market,side,MM) if side else position(market,0,0)[:6]+[0]*6
    data[8] = gain
    for j,value in enumerate(data):
        state[role,offset+8*j] = value
    for field,value in zip(("mm","im","locked"),data[9:],strict=True):
        state[role+"."+field] += value


def active(state,market):
    prefix = "book"+str(market)+"."
    for k in ("oiLong","oiShort","rawBasisLong","rawBasisShort"):
        state[prefix+k] = Q
    state[prefix+"activeLegs"] = 2


def support(state):
    # Two flat positions carry gains of 1000 each in this market.
    state.update({"book3.totalPosPnl":2000,"book3.realizedPool":400,
                  "book3.insurance":600,"book3.maxFrontBps":5000})


def signed(e,role,number):
    # Every market in these examples is uncut.
    result = 0
    for j in range(8):
        offset = 136+96*j
        if e[role,offset]%256!=0 and e[role,offset+8]==number:
            side = (e[role,offset]//256)%256
            result += (0,1,-1)[side]*e[role,offset+48]
    return result


def ledger(e,roles):
    # Accounts.owedBy, including the unpassed role where one is present.
    # Nonnegative amounts make every duplicate-free subset no larger.
    amount = sum(cash(e,r) for r in roles)
    for market in e["books"]:
        amount += sum(e.get(market+"."+field,0) for field in
                      ("realizedPool","insurance","rewardAccrued","buffer"))
    require(0<amount<=MAX,"positive funded ledger")
    return amount


def parts(state,buyer,seller,market):
    # TradeWords.Fill with quantity Q.
    reducing = max(0,-signed(state,buyer,market)),max(0,signed(state,seller,market))
    closed = min(Q,min(reducing))
    handed = min(Q-closed,max(reducing)-closed)
    return closed,handed,Q-closed-handed


def three(project,body):
    name = TARGETS[11]+" three off-mark fills"
    e = initial(11,3)
    active(e,3)
    portfolio(e,"bid",43,10000,2,MM)
    portfolio(e,"ask",44,10000,1,MM)
    extra(e,"ask",4,3,1)
    # An uninvolved short in the handover book.
    portfolio(e,"third",47,0)
    extra(e,"third",6,3,2)
    orders = [(1,1,Q,PRICE),(0,0,Q,PRICE),(0,1,Q,PRICE)]
    machine = trade_input(e,orders)
    success = machine.run(body)
    prove(name,TRUE,success)
    after = machine.e
    require(len(orders)>=2 and orders[0][0]!=0 and all(
            q>0 and price!=0 and price!=e[f"book{i}.markPrice"] and
            e[f"book{i}.tradeFeeBps"]>0 for i,(_,_,q,price) in enumerate(orders,1)),
            "order conditions")
    require([parts(e,"bid","ask",i) for i in (1,2,3)]==[(Q,0,0),(0,0,Q),(0,Q,0)],
            "both close, both open, hand over")
    require([(signed(after,"bid",i),signed(after,"ask",i)) for i in (1,2,3)]==
            [(0,0),(Q,-Q),(Q,0)] and signed(after,"third",3)==-Q,"positions")
    fees = [after[f"book{i}.rewardAccrued"] for i in (1,2,3)]
    require(fees==[0,2*FEE,FEE],"fees on additions")
    roles = ("bid","ask","third")
    vault = ledger(e,roles)
    require(vault==ledger(after,roles),"paid amounts")
    report = native(project,"trade_example_three",2,dict(gap=DIFF,fee=FEE),
                    dict(buyer=cash(e,"bid"),seller=cash(e,"ask"),collected=0),
                    dict(buyer=cash(after,"bid"),seller=cash(after,"ask"),collected=sum(fees)),
                    TRUE,success,name)
    return report,dict(quantities=[Q,Q,Q],prices=[PRICE]*3,fees=fees,vault=vault)


def short_at_mark(body):
    # Specialize the stale full-close family to a nonempty call with
    # buyer cash strictly below the sum of its maintenance margins.
    e = initial(11,1)
    portfolio(e,"bid",43,0,2,400)
    portfolio(e,"ask",44,0,1,800)
    machine = trade_input(e,[(1,1,Q,0)],slot=400)
    prove(TARGETS[11]+" short at mark",TRUE,machine.run(body))
    vault = ledger(e,("bid","ask"))
    require(cash(e,"bid")<e["bid.mm"] and Q<=-signed(e,"bid",1) and Q<=signed(e,"ask",1)
            and ledger(machine.e,("bid","ask"))==vault,"reduction at mark")
    return dict(buyer_cash=cash(e,"bid"),maintenance=e["bid.mm"],price=0,quantity=Q,vault=vault)


def credit(project,body,tag):
    name = TARGETS[tag]+" opens below initial margin"
    e = initial(tag,3)
    # In 23 the taker buys to close and then sells to open. In 11
    # the first portfolio buys both times.
    buyer,seller = ("bid","ask") if tag==11 else ("ask","bid")
    portfolio(e,"bid",43,1300 if tag==11 else 300,2,MM)
    portfolio(e,"ask",44,300 if tag==11 else 1300,1,MM,46 if tag==23 else 0)
    support(e)
    for role in ("bid","ask"):
        extra(e,role,6,3,0,1000)
    if tag==11:
        orders = [(1,1,Q,0),(0,0,Q,PRICE),(0,0,0,0)]
        machine = trade_input(e,orders)
    else:
        record(e,"context",size=144,key=46,owner=45,nonce=77,lamports=1)
        orders = [(1,1,Q,MARK),(0,0,12000,PRICE),(0,0,0,0)]
        reply = {"context.lamports":1,"context.nonce":78,"context.header":0x5445524D,
                 ("context",16):MARK,("context",24):Q,("context",32):PRICE,("context",40):Q}
        machine = trade_input(e,orders,(0,reply))
    ok = machine.run(body)
    prove(name,TRUE,ok)
    after = machine.e
    if tag==23:
        (program,roles,request,reached), = machine.calls
        prove(name+" matcher reached",TRUE,reached)
        require(program=="matcher_program" and roles==[("write","context"),("read","ask"),
                ("read","instructions")] and request==
                [514,78,65537,1,Q,MARK,1000,Q,0,2,12000,MARK,1000,0],"two matcher rows")
        require(reply["context.nonce"]==e["context.nonce"]+1 and reply["context.lamports"]>0 and
                reply["context.header"]==0x5445524D and e["context.size"]==144,
                "answer header and number")
        for i,(reduce,buys,requested,limit) in enumerate(orders[:2]):
            price = reply["context",16+16*i]
            size = reply["context",24+16*i]
            require(0<size<=requested and 0<price<=10**12 and limit>0 and
                    (price<=limit if buys else limit<=price),"quote size and price")
            if reduce:
                old = signed(e,"bid",i+1)
                require(size<=(-old if buys else old),"taker only reduces")
        # CanTrade on settled uncut books, no debt, no other margins.
        # The only credit comes from the flat positions in book 3.
        available = e["book3.realizedPool"]+e["book3.insurance"]*e["book3.maxFrontBps"]//10000
        for role,cost in ((buyer,DIFF+FEE),(seller,FEE-DIFF)):
            credit = e[role,136+96*6+64]*available//e["book3.totalPosPnl"]
            require(cash(e,role)>=cost+MM and cash(e,role)+credit>=cost+IM,
                    "Affords with unpaid credit")
        require(orders[0][0]==1 and Q<=e["book2.maxOi"] and
                PRICE-MARK<=MARK*(e["book2.imBps"]-e["book2.mmBps"])//10000 and
                all(e[m+".status"]==0 and e[m+".lastOracleSlot"]+e[m+".maxStaleness"]>=100
                    for m in e["books"]),"Fits and young prices")
    require(parts(e,"bid","ask",1)==(Q,0,0) and parts(e,buyer,seller,2)==(0,0,Q) and
            signed(after,buyer,2)==Q and signed(after,seller,2)==-Q,"positive additions")
    require(after["st_credT"]==after["st_credM"]==350 and
            cash(after,"bid")<after["bid.im"]==IM and
            cash(after,"ask")<after["ask.im"]==IM,"credit needed")
    vault = ledger(e,("bid","ask"))
    require(vault==ledger(after,("bid","ask")),"funded market")
    report = native(project,"trade_example_credit",4,dict(share=after["st_credT"]),
                    dict(buyer=cash(e,buyer),seller=cash(e,seller)),
                    dict(buyer=cash(after,buyer),seller=cash(after,seller)),TRUE,ok,name)
    return report,dict(fills=2,only_reduce=True,added=Q,cash=cash(after,"bid"),
                       initial=after["bid.im"],credit=after["st_credT"],vault=vault)


def combined_takeover(project,body):
    # Complements current_pieces (partial, restored, consecutive) and
    # current_offer_witness (whole when ready and full-lock refusal).
    name = TARGETS[15]+" local floor with another market and taker credit"
    e = initial(15,3)
    active(e,2)
    portfolio(e,"loser",44,0,1,50)
    portfolio(e,"taker",43,1650)
    portfolio(e,"third",47,0,2,MM)
    # The losing portfolio has a gain on a second open position.
    extra(e,"loser",4,2,1,1000)
    extra(e,"third",4,2,2)
    e["book2.totalPosPnl"] = 1000
    # The remaining two gains are flat and not presently payable.
    support(e)
    extra(e,"taker",6,3,0,1000)
    extra(e,"third",6,3,0,1000)
    machine = Source(e,{(1,8):MAX,(9,8):0,(17,8):0},25,100,None)
    ok = machine.run(body)
    prove(name,TRUE,ok)
    after = machine.e
    gain,share = after["st_gains"],after["st_other"]
    require(gain==1000 and cash(e,"loser")+gain>=e["loser.mm"]==2*MM and
            50<MM*3//5 and signed(e,"loser",2)==Q and signed(e,"third",1)==-Q,
            "portfolio covered but selected position below floor")
    require(signed(after,"taker",1)==Q and signed(after,"loser",1)==0 and
            signed(after,"loser",2)==Q and signed(after,"third",1)==-Q and
            share==350 and cash(after,"taker")<after["taker.im"]==IM,"credit and handover")
    roles = ("taker","loser","third")
    vault = ledger(e,roles)
    require(vault==ledger(after,roles),"takeover ledger")
    report = native(project,"trade_example_takeover",3,dict(lock=50,gain=gain,share=share),
                    dict(loser=cash(e,"loser"),taker=cash(e,"taker")),
                    dict(loser=cash(after,"loser"),taker=cash(after,"taker")),TRUE,ok,name)
    return report,dict(clauses=[4,5,6],loser_cash=cash(e,"loser"),loser_gains=gain,
                       taker_cash=cash(after,"taker"),taker_credit=share,vault=vault)


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER,"example build")
    contracts,cases = [],{}
    for tag in (11,15,23):
        key = str(tag)
        row = rows[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        frame = history["selectors"][key]
        require(row["generated"] and digest==PINS[tag][1]==row["source_sha256"]==
                build["bindings"][key]["source"]==frame["source_sha256"] and
                frame["external_calls"]==int(tag==23),"examples source")
        body = parse(raw.decode("ascii"))
        reports,examples = [],{}
        if tag==11:
            check,examples["off_mark"] = three(project,body)
            reports.append(check)
            examples["short_at_mark"] = short_at_mark(body)
        if tag==15:
            check,examples["three_markets"] = combined_takeover(project,body)
        else:
            check,examples["credit"] = credit(project,body,tag)
        reports.append(check)
        contracts.extend(reports)
        cases[key] = dict(source_sha256=digest,contracts=reports,examples=examples,
                          target=TARGETS[tag])
    return dict(targets=list(TARGETS.values()),scope=__doc__,contracts=contracts,
                selectors=cases,formal_equivalence=False)
