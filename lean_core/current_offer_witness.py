"""Specialized witnesses of the audit's sufficient admission conditions.

Execute the pinned generated bodies from fixed loaded accounts, instruction
fields and a clock. Compare their success sets and selected effects against
small independent Rootbit contracts and audit arithmetic. No callback,
intermediate, admission predicate or proof of guard success is an input.
This is a finite set of book shapes with symbolic input families. It covers
two-market close/open calls with symbolic funds and reduction flags, a
stale full close with arbitrary short locks, and whole takeovers at four
lock levels and two ages. For 23 both limits, prior and returned number,
header, rent, CPI status and selected size refusals vary. This does not
prove every market, chain, trade, matcher, or the deployed program.
Assume the fixed account loader, distinct authorized roles, valid record
layout, Sane, VaultCovers and applicable transaction setup. Word reads
model aligned account data and the specified little-endian wire fields.
For 23 model a single external return and same-size context, preserving
Core state. The quantification over all CPI handlers is outside this check.
"""
import ast
from hashlib import sha256
import json
import operator

import z3 as z

from backing_invariants import MAX, WIDE, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from rootbit_observations import observations
from source_offer import PINS

TARGETS = {
    11: ["TradeOp11.TradingWorks", "TradeOp11.ReducingAtTheMarkWorks", "TradeOp11.OnlyIf"],
    15: ["TakeoverText.Works", "TakeoverText.OnlyIf", "TakeoverText.TakerCanCarryIt"],
    23: ["TradeOp23.AnsweredTradesWork", "TradeOp23.OnlyGoodAnswers", "TradeOp23.AskedOnce"],
}

# Only the instruction subset present in these three pinned sources.
COMPARE = {ast.Eq:operator.eq,ast.NotEq:operator.ne,ast.Lt:operator.lt,
           ast.LtE:operator.le,ast.Gt:operator.gt,ast.GtE:operator.ge}


def parse(source):
    lines = [s.strip() for s in source.splitlines()]

    def expression(s):
        return ast.parse(s,mode="eval").body

    def block(i):
        result = []
        while i<len(lines):
            s = lines[i]
            if s in ("else","end","done"):
                break
            if s.startswith("if "):
                yes,i = block(i+1)
                no = []
                if lines[i]=="else":
                    no,i = block(i+1)
                require(lines[i]=="end","branch boundary")
                result.append(("if",expression(s[3:]),yes,no))
            elif s.startswith("for "):
                index,stop = s[4:].split(" in 0..")
                rows,i = block(i+1)
                require(lines[i]=="done","row boundary")
                result.append(("for",index,expression(stop),rows))
            elif s.startswith("require "):
                result.append(("require",expression(s[8:].rsplit(" else ",1)[0])))
            elif s.startswith(("store64(","invoke(")):
                result.append(("effect",expression(s)))
            elif s=="accept":
                require(i==len(lines)-1,"early accept")
                result.append(("accept",))
            else:
                left,rhs = s.split(" = ",1)
                name = left.split()[-1].split(":")[0]
                wide = left.endswith(":u128")
                result.append(("assign",expression(name),expression(rhs),wide))
            i += 1
        return result,i

    start = next(i for i,s in enumerate(lines) if s.startswith("require tag == "))
    body,end = block(start)
    require(end==len(lines) and body[-1]==("accept",),"whole generated body")
    return body


def simple(x):
    if not z.is_expr(x):
        return x
    x = z.simplify(x)
    if z.is_int_value(x):
        return x.as_long()
    if z.is_true(x) or z.is_false(x):
        return z.is_true(x)
    return x


def conjunction(a,b):
    if a is True:
        return b
    if b is True:
        return a
    return simple(z.And(a,b))


def compound(op,x,y):
    if op is ast.Div:
        return x//y if type(x)==type(y)==int else x/y
    if op is ast.Mod:
        return x%y
    if op is ast.Add:
        return x+y
    if op is ast.Sub:
        return x-y
    require(op is ast.Mult,"unsupported arithmetic")
    return x*y


class Refused(Exception):
    pass


class Source:
    """One checked source evaluation, retaining symbolic initial words.

    When a branch depends on a symbolic word, execute both arms on copies
    of the same pre-state. Merge the live locations and condition the
    guards in each arm on its own path. Conditions accumulate, so a rejected
    prefix cannot become successful through a later write or branch.
    """

    def __init__(self,initial,wire,wire_size,slot,reply):
        self.e = initial.copy()
        self.wire,self.wire_size,self.slot = wire,wire_size,slot
        self.reply,self.calls,self.path = reply,[],True
        self.predicates = []

    def guard(self,value):
        value = simple(value)
        if value is True:
            return
        if self.path is True and value is False:
            raise Refused
        self.predicates.append(value if self.path is True else z.Implies(self.path,value))

    def checked(self,value,wide=False):
        value = simple(value)
        self.guard(value>=0)
        self.guard(value<=(WIDE if wide else MAX))
        return value

    def address(self,node):
        if isinstance(node,ast.Name):
            return node.id
        require(isinstance(node,ast.Attribute),"unexpected lvalue")
        return self.expr(node.value)+"."+node.attr

    def expr(self,node):
        if isinstance(node,ast.Constant):
            require(type(node.value)==int,"non-numeric literal")
            return node.value
        if isinstance(node,(ast.Name,ast.Attribute)):
            return self.e[self.address(node)]
        if isinstance(node,ast.List):
            return [self.expr(v) for v in node.elts]
        if isinstance(node,ast.Compare):
            require(len(node.ops)==1,"nested test")
            return simple(COMPARE[type(node.ops[0])](self.expr(node.left),self.expr(node.comparators[0])))
        if isinstance(node,ast.BinOp):
            x,y = self.expr(node.left),self.expr(node.right)
            op = type(node.op)
            if op in (ast.Div,ast.Mod):
                self.guard(y!=0)
            # Emitted products and bias terms have explicit u128 casts.
            # Narrow casts end a wide subexpression before further arithmetic.
            def wide(n):
                if isinstance(n,ast.Call):
                    return n.func.id=="u128"
                if isinstance(n,ast.BinOp):
                    return wide(n.left) or wide(n.right)
                return isinstance(n,ast.Constant) and n.value>MAX
            return self.checked(compound(op,x,y),wide(node))
        require(isinstance(node,ast.Call),"unsupported expression")
        return self.call(node.func.id,[self.expr(v) for v in node.args])

    def call(self,f,args):
        e = self.e
        if f in ("u64","u128"):
            return self.checked(args[0],f=="u128")
        if f=="clock_slot":
            return self.slot
        if f=="len":
            return len(args[0])
        if f=="data_len":
            return e[args[0]+".size"]
        if f=="wire_len":
            return self.wire_size
        if f in ("wire8","wire64"):
            n, = args
            size = 1 if f=="wire8" else 8
            require(0<=n and n+size<=self.wire_size,"wire bounds")
            return self.wire[n,size]
        if f in ("load8","load64"):
            name,offset = args
            require(type(offset)==int and offset%8==0 and 0<=offset<=e[name+".size"]-8,"load")
            if name!="context" and offset in (104,112,120,128):
                value = e[name+"."+("cash","locked","mm","im")[(offset-104)//8]]
            else:
                value = e[name,offset]
            return simple(value%256) if f=="load8" else value
        if f=="key_word":
            name,j = args
            return (e[name+".key"]>>(64*j)) & MAX
        if f=="key_matches":
            name,offset,market = args
            # Position keys and market keys are concrete in these families.
            return int(all(e[name,offset+8*j]==self.call("key_word",[market,j]) for j in range(4)))
        if f=="is_zero":
            require(args==["ask",72,32],"context range")
            return int(e["ask.matcher"]==0)
        if f=="tail":
            return args[0],136
        if f=="store64":
            (name,start),offset,value = args
            require(type(offset)==int and offset%8==0 and 0<=offset<=760 and
                    (name,start+offset) in e,"store bounds")
            e[name,start+offset] = self.checked(value)
            return
        if f in ("read","write"):
            return f,args[0]
        if f=="owner_program":
            program,context,key = args
            self.guard(e[program+".key"]==e[context+".owner"])
            self.guard(key==e[context+".key"])
            return program
        if f=="prefix_words":
            count = args[0]
            require(type(count)==int and 0<=count<=len(args)-1,"payload size")
            return args[1:count+1]
        if f=="invoke":
            require(self.path is True and not self.calls and self.reply is not None,
                    "one external return")
            program,roles,(head,nonce,rows) = args
            self.calls.append((program,roles,[head,nonce,*rows],z.And(*self.predicates)))
            status,updates = self.reply
            self.guard(status==0)
            e.update(updates)
            return
        raise AssertionError("unmodeled primitive "+f)

    def branch(self,c,yes,no):
        if type(c)==bool:
            self.block(yes if c else no)
            return
        original,path = self.e,self.path
        self.path = conjunction(path,c)
        self.e = original.copy()
        self.block(yes)
        a = self.e
        self.path = conjunction(path,z.Not(c))
        self.e = original.copy()
        self.block(no)
        b = self.e
        self.e,self.path = original,path
        for name in original:
            if a[name] is not b[name]:
                original[name] = simple(z.If(c,a[name],b[name]))

    def block(self,body):
        for instruction in body:
            op = instruction[0]
            if op=="require":
                self.guard(self.expr(instruction[1]))
            elif op=="assign":
                _,left,right,wide = instruction
                self.e[self.address(left)] = self.checked(self.expr(right),wide)
            elif op=="effect":
                self.expr(instruction[1])
            elif op=="for":
                _,name,limit,rows = instruction
                count = self.expr(limit)
                require(type(count)==int and 0<=count<=16,"row count")
                for i in range(count):
                    self.e[name] = i
                    if name in ("market_index","fill_index"):
                        self.e["market"] = self.e["books"][i]
                    self.block(rows)
            elif op=="if":
                self.branch(self.expr(instruction[1]),*instruction[2:])
            else:
                require(op=="accept","unsupported action")

    def run(self,body):
        try:
            self.block(body)
        except Refused:
            return z.BoolVal(False)
        return z.And(*self.predicates) if self.predicates else z.BoolVal(True)


# Audit/TradeWords and TakeoverWords specialized to the numbers below.
# Both sides are uncut. No gains, debt, credit, or unsettled index moves.
Q,MARK,PRICE = 10_000,1_000_000,1_050_000
MM_RATE,IM_RATE,FEE_RATE = 1000,2000,100
OLD_SLOT = 5


def up(a,b):
    return (a+b-1)//b


VALUE = up(Q*MARK,1_000_000)
MM = max(1,up(VALUE*MM_RATE,10000))
IM = max(1,up(VALUE*IM_RATE,10000))
FEE = up(VALUE*FEE_RATE,10000)
DIFF = up(Q*(PRICE-MARK),1_000_000)


def record(e,role,**fields):
    e[role] = role
    for key,value in fields.items():
        e[role+"."+key] = value


def position(number,side,lock):
    # The full key occupies four consecutive little-endian words.
    return [1+256*side,number,100+number,200+number,300+number,400+number,Q,0,0,MM,IM,lock]


def portfolio(e,role,owner,free,side=0,lock=0,matcher=0):
    record(e,role,marker=0x4F4C4650,size=904,holder=owner,exchange=41,
           cash=free,locked=lock,mm=MM if side else 0,im=IM if side else 0,matcher=matcher)
    for i in range(8):
        values = position(1,side,lock) if side and i==OLD_SLOT else [0]*12
        for j,value in enumerate(values):
            e[role,136+96*i+8*j] = value


def initial(tag,count):
    # For 15 the equal short interest is held by an uninvolved account.
    books = ["book"+str(i+1) for i in range(count)]
    e = {"tag":tag,"books":books,"takeover_books" if tag==15 else "trade_books":books}
    record(e,"dex",marker=0x58454450,key=41)
    for i,market in enumerate(books,1):
        size = Q if i==1 else 0
        key = sum((100*(j+1)+i)<<(64*j) for j in range(4))
        record(e,market,key=key,marker=0x50544B4D,status=0,pad=0,maxFrontBps=0,number=i,
               exchange=41,imBps=IM_RATE,mmBps=MM_RATE,minMm=1,markPrice=MARK,
               lastOracleSlot=90,maxStaleness=10,tradeFeeBps=FEE_RATE,liqFeeBps=100,
               kLong=0,kShort=0,oiLong=size,oiShort=size,rawBasisLong=size,rawBasisShort=size,
               activeLegs=2 if size else 0,maxOi=50_000,realizedPool=0,insurance=0,totalPosPnl=0,
               insFronted=0,rewardAccrued=0,premiumEwma=2**62,premiumSlot=90,maxMoveBps=10,
               fundingCfg=0,fundingOwed=2**62,rewardRecipient=77)
    if tag==15:
        record(e,"owner",key=43)
    else:
        record(e,"buyer",key=43)
        if tag==11:
            record(e,"seller",key=44)
        else:
            record(e,"matcher_program",key=45)
            record(e,"instructions")
    return e


def trade_input(e,orders,reply=None,slot=100):
    # Byte offsets of TradeText.orders. Unlike a callback model this table
    # is read repeatedly by both traversals. Quantities and limits are not
    # passed directly to the fill step.
    wire = {}
    for i,(flag1,flag2,n,p) in enumerate(orders):
        offset = 1+18*i
        wire[offset,1],wire[offset+1,1] = flag1,flag2
        wire[offset+2,8],wire[offset+10,8] = n,p
    return Source(e,wire,1+18*len(orders),slot,reply)


def account_after(e,role,free,number=0,side=0):
    """Re-read all eight rows, including cleared tails, after acceptance."""
    tests = [e[role+".cash"]==free,e[role+".locked"]==(MM if side else 0),
             e[role+".mm"]==(MM if side else 0),e[role+".im"]==(IM if side else 0)]
    for i in range(8):
        row = position(number,side,MM) if side and i==0 else [0]*12
        tests.extend(e[role,136+96*i+8*j]==word for j,word in enumerate(row))
    return z.And(*tests)


def market_after(e,number,size,reward=0):
    name = "book"+str(number)+"."
    return z.And(e[name+"activeLegs"]==(2 if size else 0),e[name+"rewardAccrued"]==reward,
                 *(e[name+k]==size for k in ("oiLong","oiShort","rawBasisLong","rawBasisShort")),
                 *(e[name+k]==0 for k in ("realizedPool","insurance","totalPosPnl","insFronted")))


def native(project,name,count,args,before,after,domain,source,label):
    def val(v):
        return z.IntVal(v) if type(v)==int else v

    def fields(d):
        return {"balances."+k:val(v) for k,v in d.items()}

    inputs = {"balances.key":z.IntVal(111),**{k:val(v) for k,v in args.items()},**fields(before)}
    # The iff proof is over the input domain, separate from the successful
    # output check. The post-state comes from executing the generated code.
    return observations(project,name,count,inputs,fields(after),None,
                        z.And(domain,source),label,admission=(domain,source))


def mixed(project,tag,body):
    # A full close at mark and a fee-bearing opening across two markets.
    # In 23 the taker changes sides. The last quote is a partial fill.
    label = TARGETS[tag][0]
    free_b,free_s,rb,rs = z.Ints("free_b free_s reduce_b reduce_s")
    quoted = z.Int("quoted_quantity")
    first,last,nonce,echo,header,rent,code = z.Ints(
        "buy_limit sell_limit previous_nonce returned_nonce reply_header lamports result_code")
    e = initial(tag,2)
    buyer,seller = ("bid","ask") if tag==11 else ("ask","bid")
    x,y = (free_b,free_s) if tag==11 else (free_s,free_b)
    portfolio(e,"bid",43,x,2,MM)
    portfolio(e,"ask",44,y,1,MM,46 if tag==23 else 0)
    # Independent inequalities in the audit use signed costs and margins.
    # Opening in the second market uses the released first lock, with
    # no gains from other positions. All free balances through the
    # CanTrade sum bound are eligible, including those below the margins.
    domain = z.And(words(free_b,free_s),free_b+free_s+2*MM+DIFF+2*FEE<=MAX,
                   0<=rs,rs<=255,0<=rb,rb<=255)
    args = dict(operation=tag,buyer_reduce=rb,seller_reduce=rs,previous=0,echo=0,header=0,
                rent=0,result_code=0,buy_limit=0,sell_limit=0,quoted_qty=0)
    if tag==11:
        source = trade_input(e,[(1,1,Q,0),(rb,rs,Q,PRICE)])
        accepted = source.run(body)
        allowed = z.And(rb==0,rs==0)
        answered = True
    else:
        # The maker has no "only reduce" input. It buys on fill two.
        args.update(buyer_reduce=0,previous=nonce,echo=echo,header=header,rent=rent,
                    result_code=code,buy_limit=first,sell_limit=last,quoted_qty=quoted)
        domain = z.And(domain,words(first,last,nonce,echo,header,rent,code),
                       z.Or(quoted==0,quoted==Q,quoted==12001))
        record(e,"context",size=144,key=46,owner=45,nonce=nonce,lamports=1)
        reply = {"context.lamports":rent,"context.nonce":echo,"context.header":header,
                 ("context",16):MARK,("context",24):Q,("context",32):PRICE,("context",40):Q}
        orders = [(1,1,Q,first),(rs,0,12_000,last)]
        source = trade_input(e,orders,(code,reply))
        filled = source.run(body)
        declined = []
        for size in (0,12001):
            bad = {**reply,("context",40):size}
            rejected = trade_input(e,orders,(code,bad)).run(body)
            prove("TradeOp23.OnlyGoodAnswers rejects size "+str(size),
                  z.And(domain,quoted==size),z.Not(rejected))
            declined.append(z.And(quoted==size,rejected))
        accepted = z.Or(z.And(quoted==Q,filled),*declined)
        allowed = z.And(first!=0,last!=0)
        next_number = z.If(nonce==MAX,0,nonce+1)
        answered = z.And(code==0,rent>0,header==0x5445524D,echo==next_number,
                         MARK<=first,last<=PRICE,rs==0,quoted>0,quoted<=12000)
    # Fill.Fits: the signed flags fit, both markets are young and active,
    # interest starts at zero in market two, and the price is inside its band.
    require(0<Q<=12_000 and Q<=50_000 and 0<MARK<=PRICE<=10**12 and
            PRICE-MARK<=MARK*(IM_RATE-MM_RATE)//10000 and VALUE<=10**17,"Fits numeric facts")
    cost_b,cost_s = DIFF+FEE,FEE-DIFF
    enough = z.And(*(z.And(c+IM<=f+MM,c+MM<=f+MM) for c,f in
                     ((cost_b,free_b),(cost_s,free_s))))
    predicted = z.And(allowed,answered,enough)
    prove(label+" specialized admission and refusal",domain,accepted==predicted)
    prove(label+" insufficient buyer funds",z.And(domain,allowed,answered,
          free_b+MM==cost_b+IM-1,free_s+MM==cost_s+IM),z.Not(accepted))
    if tag==23:
        (program,roles,payload,reached), = source.calls
        expected = [514,next_number,65537,1,Q,MARK,IM_RATE-MM_RATE,Q,
                    0,2,12000,MARK,IM_RATE-MM_RATE,0]
        require(program=="matcher_program" and roles==[("write","context"),("read","ask"),
                ("read","instructions")],"matcher call metas")
        prove("TradeOp23 preflight reaches the matcher iff orders allowed",domain,reached==allowed)
        prove("TradeOp23.AskedOnce two packed rows",z.And(domain,allowed),
              z.And(*(x==y for x,y in zip(payload,expected,strict=True))))
        prove("TradeOp23 unchanged number refused",z.And(domain,allowed,enough,echo==nonce,
              code==0,rent>0,header==0x5445524D,quoted==Q,rs==0,first==MARK,last==PRICE),
              z.Not(accepted))
        prove("TradeOp23 accepts wrapped nonce at both exact limits",z.And(domain,enough,
              answered,first==MARK,last==PRICE,nonce==MAX),accepted)
    e = source.e
    prove(label+" final portfolios, fees and interest",z.And(domain,accepted),z.And(
        account_after(e,buyer,free_b-cost_b,2,1),account_after(e,seller,free_s-cost_s,2,2),
        market_after(e,1,0),market_after(e,2,Q,2*FEE)))
    return native(project,"offer_witness_trade",2,args,dict(buyer=free_b,seller=free_s),
                  dict(buyer=e[buyer+".cash"],seller=e[seller+".cash"]),domain,accepted,label)


def close(project,body):
    label = TARGETS[11][1]
    a,b,n = z.Ints("short_lock long_lock reduce_quantity")
    domain = z.And(words(a,b),a<=MM,b<=MM,z.Or(n==Q,n==Q+1))
    e = initial(11,1)
    portfolio(e,"bid",43,0,2,a)
    portfolio(e,"ask",44,0,1,b)
    # Test both sides of the only-reduce boundary on a stale market.
    # Zero free cash permits either lock to be arbitrarily short.
    runs = [trade_input(e,[(1,1,q,0)],slot=400) for q in (Q,Q+1)]
    exact,too_much = [run.run(body) for run in runs]
    accepted = z.If(n==Q,exact,too_much)
    prove(label+" all locks, including a zero lock",domain,accepted==(n<=Q))
    prove("TradeOp11.OnlyIf over-reduction refused",z.And(domain,n>Q),z.Not(accepted))
    e = runs[0].e
    prove(label+" release both locks and clear the positions",z.And(domain,accepted),z.And(
        account_after(e,"bid",a),account_after(e,"ask",b),market_after(e,1,0)))
    return native(project,"offer_witness_close",4,dict(requested=n),
                  dict(left_lock=a,right_lock=b,left_free=0,right_free=0),
                  dict(left_lock=e["bid.locked"],right_lock=e["ask.locked"],
                       left_free=e["bid.cash"],right_free=e["ask.cash"]),domain,accepted,label)


def takeover(project,body):
    label = TARGETS[15][0]
    free,lock,age = z.Ints("taker_free old_lock oracle_age")
    locks = (0,50,100,MM)
    ages = (10,11)
    domain = z.And(words(free),free+lock<=MAX,z.Or(*(lock==l for l in locks)),
                   z.Or(*(age==n for n in ages)))
    # TakeoverWords.enough, .smallest and .needed on the uncut side.
    # With each deficient lock the maximum request takes the entire
    # position. The fourth lock is full, so the takeover is refused.
    liq = 100

    def enough(shortfall):
        value = up((shortfall+6)*10000,MM_RATE-liq)
        return up(value*1_000_000,MARK)

    smallest = max(1,up(up(1*10000,MM_RATE)*1_000_000,MARK),enough(0))
    accepted = []
    new_free,new_lock = z.IntVal(0),z.IntVal(0)
    for held in locks:
        target = max(smallest,enough(MM-held))
        needed = Q if max(0,Q-target)<=smallest else target
        require(held==MM or needed==Q,"full takeover instance")
        for old in ages:
            initial_state = initial(15,1)
            portfolio(initial_state,"taker",43,free)
            portfolio(initial_state,"loser",44,0,1,held)
            source = Source(initial_state,{(1,8):MAX},9,90+old,None)
            result = source.run(body)
            case = z.And(lock==held,age==old)
            accepted.append(z.And(case,result))
            e = source.e
            new_free = z.If(case,e["taker.cash"],new_free)
            new_lock = z.If(case,e["loser.locked"],new_lock)
            if held<MM and old<=10:
                fee = min((Q*MARK//1_000_000)*liq//10_000,held*Q//Q)
                prove(label+" full handover at lock "+str(held),z.And(domain,case,result),
                      z.And(account_after(e,"taker",free+fee-MM,1,1),
                            account_after(e,"loser",0),market_after(e,1,Q)))
    source_ok = z.Or(*accepted)
    # CanBeTaken reduces to an actual short lock here. No other position
    # or gain exists. TakerIsReady asks for the whole IM *before* the fee,
    # whereas TakerCanCarryIt looks at funds after receiving the fee.
    allowed = z.And(age<=10,lock<MM)
    fee = z.If(lock<=100,lock,100)
    prove(label+" sufficient pre-trade funds",z.And(domain,allowed,free>=IM),source_ok)
    prove("TakeoverText.OnlyIf full lock refused",z.And(domain,lock==MM,age==10,free>=IM),
          z.Not(source_ok))
    prove("TakeoverText.TakerCanCarryIt specialized boundary",domain,
          source_ok==z.And(allowed,free+fee>=IM))
    prove("TakeoverText fee can bridge a shortfall",z.And(domain,allowed,lock==50,free==IM-50),
          source_ok)
    return native(project,"offer_witness_takeover",2,dict(age=age),
                  dict(taker=free,loser_lock=lock),dict(taker=new_free,loser_lock=new_lock),
                  domain,source_ok,label)


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER,"witness build")
    selectors,contracts = {},[]
    for tag in (11,15,23):
        key = str(tag)
        row = inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        frame = history["selectors"][key]
        require(row["generated"] and digest==PINS[tag][1]==row["source_sha256"]==
                build["bindings"][key]["source"]==frame["source_sha256"] and
                frame["external_calls"]==int(tag==23),"witness binding "+key)
        body = parse(raw.decode("ascii"))
        reports = [takeover(project,body) if tag==15 else mixed(project,tag,body)]
        if tag==11:
            reports.append(close(project,body))
        require(all(c["admission_checked"] for c in reports),"witness admission")
        selectors[key] = dict(source_sha256=digest,targets=TARGETS[tag],contracts=reports)
        contracts.extend(reports)
    return dict(targets=[s for names in TARGETS.values() for s in names],scope=__doc__,
                selectors=selectors,contracts=contracts,formal_equivalence=False)
