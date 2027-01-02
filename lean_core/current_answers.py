"""Core 23. Successful source calls imply AskedOnce and OnlyGoodAnswers.

Use Sane for the maker position encoding and unique active market IDs
within each portfolio. The ABI supplies distinct loaded roles, a stable
instruction, the group of at most 16 markets in order, the clock and
little-endian word reads. Assume the checked source control semantics,
correct CPI account forwarding and that only the passed writer can be
changed by the external call. The owner's resume checks are interpreted
below. No fixed context length, successful matcher, particular reply,
economic fill or callback result is a premise for the protocol lemmas.
A rejected call has no obligation to deliver a valid answer.

This is a decomposition of the generated source with a checked protocol
projection. It does not prove admission of the entire trade, the matcher
implementation, instruction execution, the compiler or the Lean bridge.
"""
import ast
from hashlib import sha256
import inspect
import json
import re
from types import SimpleNamespace

import z3 as z
from rb import compiler, owner_call
from backing_invariants import MAX, WIDE, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_offer_witness import native
from current_trading import block as fragment
from source_offer import PINS, shape

ASK = "TradeOp23.AskedOnce"
GOOD = "TradeOp23.OnlyGoodAnswers"
ZERO = z.IntVal(0)


def control(source):
    """Identify the actual loop guards, the sole CPI and its visible data."""
    shape(23,source)
    lines = [s.strip() for s in source.splitlines()]
    paths,stack = {},[]
    for i,s in enumerate(lines):
        paths[i] = tuple(stack)
        if s.startswith(("if ","for ")):
            stack.append(i)
        elif s=="else":
            stack[-1] = -stack[-1]
        elif s in ("end","done"):
            stack.pop()
    require(not stack and [i for i,s in enumerate(lines) if s.startswith("invoke(")]==[968]
            and not paths[968] and lines[-1]=="accept" and lines.count("accept")==1,"one CPI")
    require(all(paths[i]==(110,778) for i in (779,896,961)) and
            all(paths[i]==(973,978) for i in (979,980,981,982,983,1202,1212,1243))
            and all(not paths[i] for i in (966,967,969,970,971,972,3459)),
            "conditional bypass of protocol gate")
    require(lines[8]=="account context mut prefix header:u64 nonce:u64 answers:opaque128" and
            lines[9]=='account instructions pinned "Sysvar1nstructions1111111111111111111111111"' and
            lines[22:25]==["require ask.matcher == context.key else 35",
                           "require context.owner == matcher_program.key else 51",
                           "require context.lamports != 0 else 32"],"target and sysvar")
    require(not any(s.startswith("store") or re.match(r"\w+\.\w+ = ",s)
                    for s in lines[:968]),"mutation before request")
    require(not any(s.startswith("context.") or s.startswith("store64(tail(context)")
                    for s in lines[969:]),"post-CPI writer changed")
    require(not any(re.match(r"(leg_\w+|quote_\w+|read_(8|13|14|15|17|18|19)) = ",s)
                    for s in lines),"order, quote or market input overwritten")
    require([s for s in lines if s.startswith("nonce = ")]==["nonce = context.nonce + 1"]
            and [s for s in lines if "load64(context," in s]==lines[981:983],
            "nonce overwrite or extra reply rows")
    require(lines[38]=="var st_slot:u64 = clock_slot()" and
            not any(s.startswith("st_slot = ") for s in lines[:968]),"request timestamp")
    require(lines[150]=="let row1:u64 = 136 + u64(idx1) * 96" and
            lines[211:219]==["var read_27:u64 = 0","if idx1 < 8",
            "read_27 = load64(ask, row1 + 0)","end","var read_28:u64 = 0","if idx1 < 8",
            "read_28 = load64(ask, row1 + 48)","end"],"maker words")
    fields = ["kLong","oiLong","rawBasisLong","kShort","oiShort","rawBasisShort","number",
              "realizedPool","insurance","totalPosPnl","insFronted","markPrice","imBps","mmBps",
              "minMm",None,"lastOracleSlot","maxStaleness"]
    for i,field in enumerate(fields,2):
        if field:
            require(lines[149+i]==f"let read_{i}:u64 = market.{field}","market binding")
    require(lines[166]=="let read_17:u64 = u64(market.marker) + u64(market.status) * 4294967296 + "
            "u64(market.pad) * 1099511627776 + u64(market.maxFrontBps) * 281474976710656",
            "market status packing")
    # The offer array is initialized once. The only assignments select
    # one slot by the current number of earlier positive quantities.
    names = [f"offer{i}_{j}" for i in range(8) for j in range(6)]
    require(lines[46:94]==[f"var {k}:u64 = 0" for k in names],"empty vector")
    row = ["request_calc40","read_8","leg_qty","read_13","request_calc34","request_calc18"]
    for i in range(8):
        start = 897+8*i
        require(lines[start:start+8]==[f"if offered == {i}",
            *(f"offer{i}_{j} = {v}" for j,v in enumerate(row)),"end"],"request vector slot")
    require(sum(bool(re.match(r"offer\d+_\d+ = ",s)) for s in lines)==48 and
            lines[896]=="require offered < 8 else 35" and
            lines[961:964]==["offered = offered + 1","end","done"] and
            lines[966:968]==["let head:u64 = 2 + offered * 256","let words:u64 = offered * 6"],
            "unpacked offer or cursor")
    target,roles,args = ast.parse(lines[968],mode="eval").body.args
    callee,writer,stored = owner_call.binding(target,roles)
    require((callee,writer,ast.unparse(stored))==("matcher_program","context","ask.matcher")
            and [ast.unparse(t) for t in roles.elts]==["write(context)","read(ask)","read(instructions)"]
            and len(args.elts)==3 and [ast.unparse(t) for t in args.elts[:2]]==["u64(head)","u64(nonce)"]
            and [t.id for t in owner_call.prefix_words(args.elts[2])]==["words",*names],
            "given permissions or row serialization")
    # Guard the compiler-specific operator semantics used here. No claim
    # that the emitted machine code implements the source follows from it.
    implementation = inspect.getsource(compiler)
    for marker in ('self.check(">", 2, capacity, 3 << 32)','self.alu("*", 2, 8)',
                   'self.alu("+", 2, size - capacity*8)','self.check("!=", 0, 0, 12)',
                   'owner_call.resume(self, callee, writer, infos)'):
        require(marker in implementation,"owner call model drift")
    return lines


def maker_lookup():
    # Sane gives unique market IDs. A matching key has the market's
    # own ID. The converse follows from the emitted key guard on the
    # first ID hit. No stronger global uniqueness of market IDs is used.
    idx,found = z.IntVal(8),z.IntVal(8)
    number,market = z.Ints("number market")
    ids,keys,used = (z.IntVector(s,8) for s in ("id","key","occupied"))
    ok,domain,hits = [],[],[]
    for i in range(8):
        candidate = z.And(used[i]!=0,ids[i]==number)
        visible = z.And(used[i]!=0,keys[i]==market)
        domain.append(z.Implies(visible,candidate))
        hits.append(z.If(candidate,1,0))
        first = z.And(candidate,idx==8)
        ok.append(z.Implies(first,keys[i]==market))
        idx = z.If(first,i,idx)
        found = z.If(visible,i,found)
    domain.append(z.Sum(hits)<=1)
    prove(ASK+" maker lookup",z.And(*domain,*ok),z.And(idx==found,0<=idx,idx<=8,
          z.Implies(idx<8,136+96*idx+96<=904)))


def scalar(lines,env):
    return fragment([s.replace("request_calc","calc").replace("step_fn2_calc","calc")
                     .replace("fn1_calc","calc") for s in lines],env)


def contracts(lines):
    # No hit and a retained flat gain both give side = raw = 0. On
    # one sided leg the absolute signed position is its contract count.
    header,raw = z.Ints("position_header units")
    side = (header/256)%256
    sane = z.And(words(header,raw),side<=2,(side==0)==(raw==0))
    read = scalar(lines[239:253],dict(read_27=header,read_28=raw))
    prove(ASK+" side decoding",sane,z.And(read.ok,read[5]==z.If(side==1,raw,0),
          read[8]==z.If(side==2,raw,0)))
    names = ("read_2","read_3","read_4","read_5","read_6","read_7")
    env = dict(zip(names,z.Ints("long_index long_oi long_units short_index short_oi short_units"),
                   strict=True))
    # These names are operands, not destinations in the request fragment.
    p = fragment([s.replace("request_calc","calc") for s in lines[780:818]],
                 dict(env,fn1_calc5=read[5],fn1_calc8=read[8]))
    pick = lambda i,j:z.If(side==1,env[i],z.If(side==2,env[j],0))
    prove(ASK+" actual long or short operands",z.And(sane,words(*env.values())),
          z.And(p.ok,p[14]==raw,p[9]==pick("read_3","read_6"),p[13]==pick("read_4","read_7")))
    # Instantiate the actual u128 quotient, not a caller-supplied amount.
    x,c,d = z.Ints("selected_raw selected_interest selected_basis")
    q = scalar(lines[818:828],{14:x,9:c,13:d})
    expected = z.If(d<=c,x,x*c/d)
    prove(ASK+" makerContracts expression",words(x,c,d),q[18]==expected,"QF_NIA")
    # Floor(x*c/d)*d <= x*c for d>0. The extra bound below proves that
    # the full product and quotient fit at both casts on a cut side.
    a,b,t,k = z.Reals("units_r interest_r basis_r floor_r")
    prove(ASK+" quotient width",z.And(0<=a,a<=MAX,0<=b,b<t,t<=MAX,k>=0,k*t<=a*b),
          z.And(a*b<=WIDE,k<=a),"QF_NRA")


def request(project,lines):
    # The preceding two lemmas supply the side and held word on every
    # visit. Prove the full request record parametrically in those words.
    buys,slot,last,age,side,held,number,qty,mark,im,mm,limit = z.Ints(
        "direction slot last age direction_maker held id qty mark im mm limit")
    # Decode status directly from an arbitrary loaded word. Split
    # the byte extraction into the two Euclidean decompositions to
    # avoid solving one large modular equation over the whole record.
    packed = z.Int("market_word")
    high = packed/2**32
    low = packed%2**32
    status = high%256
    prove(ASK+" market word lanes",words(packed),
          z.And(0<=high,high<2**32,packed==high*2**32+low,0<=low,low<2**32))
    lane = z.Int("market_high")
    prove(ASK+" status byte",z.And(0<=lane,lane<2**32),z.And(
          lane==lane/256*256+lane%256,0<=lane%256,lane%256<256))
    domain = z.And(words(buys,packed,slot,last,age,side,held,number,qty,mark,im,mm,limit),
                   buys<256,side<=2,qty>0)
    # Only the zero-vs-positive tests on the two side operands remain.
    p = fragment([lines[779],*[s.replace("request_calc","calc") for s in lines[828:896]]],
                 dict(leg_limit=limit,read_14=im,read_15=mm,read_17=packed,st_slot=slot,
                      read_18=last,read_19=age,read_13=mark,leg_buys=buys,
                      fn1_calc5=z.If(side==1,1,0),fn1_calc8=z.If(side==2,1,0)))
    young = z.And(status==0,mark>0,slot<=last+age)
    flags = z.If(buys!=0,1,0)+z.If(young,0,256)+65536*side
    prove(ASK+" flag reductions",domain,z.And(*p.flags))
    prove(ASK+" six-word row",domain,z.And(p.ok==z.And(limit!=0,mm<=im),
          z.Implies(p.ok,z.And(p[40]==flags,p[34]==im-mm,p[40]%256==z.If(buys!=0,1,0),
                              p[40]/256%256==z.If(young,0,1),p[40]/65536==side))))
    args = dict(buys=buys,status=status,now_slot=slot,oracle=last,age=age,side=side,
                held=held,number=number,qty=qty,mark=mark,im=im,mm=mm,limit=limit)
    after = dict(flags=p[40],market_id=number,amount=qty,price=mark,band=p[34],contracts=held)
    return native(project,"answer_request",6,args,dict.fromkeys(after,ZERO),after,domain,p.ok,
                  ASK+" row")


class Resume:
    """Interpret the comparisons emitted by the pinned owner-call resume."""
    abi_errors = {}
    reg_input = False

    def __init__(self,program,writer,length,info):
        self.data = {("matcher_program",8):program,("context",40):writer,("context",80):length,
                     (owner_call.FP,16):info}
        self.reg = {}
        self.guards = []

    def error(self,code):
        return code

    def base(self,account,scratch):
        return account.name

    def compare_keys(self,left,right,error):
        self.guards.append(self.data[left]==self.data[right])

    def load(self,register,base,offset):
        self.reg[register] = self.data[base,offset]

    def check(self,op,left,right,error,reg=False):
        x,y = self.reg[left],self.reg[right] if reg else right
        self.guards.append({"!=":x==y,"<":x>=y}[op])


def response(project,lines):
    # A completely arbitrary same- or changed-length context. The two
    # size views are not assumed equal. The SVM status is not assumed zero.
    code,previous,header,echo,rent,length,reported,program,owner = z.Ints(
        "status_code previous result_header echo rent result_length info_length callee context_owner")
    c = Resume(program,owner,length,reported)
    c.owner_reply = ("matcher_program","context")
    owner_call.resume(c,SimpleNamespace(name="matcher_program"),
                      SimpleNamespace(name="context",minimum=8+8+128),0)
    require(len(c.guards)==2,"resume comparison count")
    prefix = [s.replace("context.nonce","previous").replace("nonce","calc1") for s in lines[41:45]]
    post = [s.replace("context.nonce","echo").replace("context.header","header")
            .replace("context.lamports","rent").replace("nonce","calc1") for s in lines[969:972]]
    p = fragment(prefix+post,dict(previous=previous,echo=echo,header=header,rent=rent))
    domain = z.And(words(code,previous,header,echo,rent,length,reported),
                   0<=program,program<2**256,0<=owner,owner<2**256)
    gate = z.And(code==0,*c.guards,p.ok)
    number = z.If(previous==MAX,0,previous+1)
    magic = int.from_bytes(b"MRET","little")
    prove(GOOD+" header and number",domain,z.And(p[1]==number,
          gate==z.And(code==0,length==reported,length>=144,rent>0,
                      header%2**32==magic,header/2**32==0,echo==number)))
    fields = dict(header=header,echo=echo,rent=rent,length=length)
    args = dict(code=code,previous=previous,info_len=reported)
    report = native(project,"answer_reply",5,args,fields,fields,domain,gate,GOOD+" post-CPI prefix")
    return report,domain,gate,(header,echo,previous,length)


def quote(project,lines):
    # No assumption about the amounts, the limit or the decision of the
    # external program. These guards dominate every successful fill.
    j,count,buys,requested,limit,price,size = z.Ints("rank offered buys requested limit price size")
    domain = z.And(words(j,count,buys,requested,limit,price,size),buys<256,count<=8)
    p = scalar([lines[979],*lines[1155:1159],*lines[1193:1244]],
               dict(consumed=j,offered=count,leg_buys=buys,leg_qty=requested,leg_limit=limit,
                    quote_price=price,quote_size=size))
    prove(GOOD+" flag reductions",domain,z.And(*p.flags))
    expected = z.And(j<count,0<size,size<=requested,0<price,price<=10**12,
                     z.If(buys!=0,price<=limit,limit<=price))
    prove(GOOD+" quantity, price and signed limit",domain,p.ok==expected)
    before = dict(price=price,quantity=size,at_price=ZERO,at_qty=ZERO)
    after = dict(price=price,quantity=size,at_price=16+16*j,at_qty=24+16*j)
    report = native(project,"answer_quote",6,dict(index=j,count=count,buys=buys,
                  requested=requested,limit=limit),before,after,domain,p.ok,GOOD+" quote")
    return report,p.ok,(j,count,buys,requested,limit,price,size)


def encoding():
    # All little-endian header, maker and reply words use the same
    # eight-byte representation. The packed flags occupy the low bytes.
    w = z.Int("encoded_word")
    prove(ASK+" low byte and tail",words(w),z.And(
          w==w%256+256*(w/256),0<=w%256,w%256<256,0<=w/256))
    # Eight applications of that identity. The final tail of a word
    # is zero by the width bound, without a separate premise on it.
    tails,digits = z.IntVector("tail",9),z.IntVector("digit",8)
    decomposition = z.And(tails[0]==w,words(w),tails[8]>=0,
          *(z.And(d>=0,d<256,tails[i]==d+256*tails[i+1]) for i,d in enumerate(digits)))
    prove(ASK+" word round trip",decomposition,z.And(tails[8]==0,
          z.Sum(*(d*(256**i) for i,d in enumerate(digits)))==w))
    n = z.Int("selected_count")
    head = 2+256*n
    prove(ASK+" request framing",z.And(0<=n,n<=8),
          z.And(head%256==2,head/256==n,6*n<=48,16+8*(6*n)==16+48*n))


def traversal(lines):
    # Symbolic tokens stand for complete six-word rows. Enumerate only
    # the length and predicates that *can affect* their permutation.
    # This covers all 2^0 + ... + 2^16 masks, not a sample of books.
    require(lines[115:119]==[s.replace("fill_index","market_index") for s in lines[974:978]]
            and lines[778]==lines[978]=="if leg_qty != 0","different wire selection")
    cursors = [s for s in lines if re.match(r"(?:var )?(offered|consumed)(?::u64)? = ",s)]
    require(cursors==["var offered:u64 = 0","offered = offered + 1",
                      "var consumed:u64 = 0","consumed = consumed + 1"],"cursor overwrite")
    require(lines[979:984]==["require consumed < offered else 32",
            "let quote_at:u64 = 16 + consumed * 16",
            "let quote_price:u64 = load64(context, quote_at)",
            "let quote_size:u64 = load64(context, quote_at + 8)","consumed = consumed + 1"]
            and lines[3459]=="require consumed == offered else 32","quote indexing")
    # The instruction is immutable throughout preflight and fill.
    # Row identity i denotes the market and all four order fields, so
    # the same token supplies the direction and the limit. The limit is
    # absent from the CPI payload. Empty orders consume no quote.
    masks,overflows = 0,0
    ranks = set()
    for n in range(17):
        for mask in range(1<<n):
            masks += 1
            source = [None]*8
            offered = 0
            for i in range(n):
                if mask & (1<<i):
                    if offered==8:
                        break
                    source[offered] = i
                    offered += 1
            else:
                # Both the emitted prefix and the audit's List.filter
                # are in order of passed markets, including zero rows.
                orders = [i for i in range(n) if mask & (1<<i)]
                require(source[:offered]==orders,"request zipIdx")
                ranks.add(offered)
                consumed = 0
                for i in range(n):
                    if mask & (1<<i):
                        require(consumed<offered and source[consumed]==i and
                                16+16*consumed+16<=144,"answer zipIdx")
                        consumed += 1
                require(consumed==offered,"leftover quote")
                continue
            overflows += 1
            require(mask.bit_count()>8 and offered==8,"capacity refusal")
    require(masks==131071 and ranks==set(range(9)),"incomplete filter partition")
    return dict(filter_masks=masks,capacity_refusals=overflows,request_counts=sorted(ranks))


def combine(reply,quote):
    # One post-CPI prefix, with arbitrary words. The traversal certificate
    # identifies order j with exactly one positive-size wire record and
    # invokes the quote gate on the matching pair of words. Non-traded
    # records contribute no predicates. Unused response rows are arbitrary.
    _,reply_domain,reply_gate,(header,echo,previous,length) = reply
    _,quote_gate,variables = quote
    count = variables[1]
    answer = [header,echo,*z.IntVector("answer_data",16)]
    buys,qty,limit = [z.IntVector(name,8) for name in ("flags","quantity","limit")]
    domain = [reply_domain,words(count,*answer,*buys,*qty,*limit),count<=8]
    accepted = [reply_gate]
    good = [length>=144,header%2**32==int.from_bytes(b"MRET","little"),header/2**32==0,
            echo==z.If(previous==MAX,0,previous+1)]
    for i in range(8):
        price,size = answer[2+2*i:4+2*i]
        domain.append(buys[i]<256)
        inputs = (z.IntVal(i),count,buys[i],qty[i],limit[i],price,size)
        gate = z.substitute(quote_gate,*zip(variables,inputs,strict=True))
        accepted.append(z.Implies(i<count,gate))
        good.append(z.Implies(i<count,z.And(0<price,price<=10**12,0<size,size<=qty[i],
                      z.If(buys[i]!=0,price<=limit[i],limit[i]<=price))))
    # Check the antecedent is satisfiable at every length. Prove only
    # the direction stated by OnlyGoodAnswers. Good quotes alone cannot
    # guarantee that all settlement and margin checks will succeed.
    premise = z.And(*domain,*accepted)
    for n in range(9):
        prove(GOOD+" feasible protocol length "+str(n),z.And(premise,count==n),length>=144)
    prove(GOOD+" shared final context, all traded orders",premise,z.And(*good))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["23"]
    verify_image(build,(project/"program.elf").read_bytes())
    raw = (project/row["output"]).read_bytes()
    digest = sha256(raw).hexdigest()
    frame = history["selectors"]["23"]
    require(build["owner_reply"]=={"23":["matcher_program","context"]} and
            build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER and row["generated"] and
            digest==PINS[23][1]==row["source_sha256"]==build["bindings"]["23"]["source"]==
            frame["source_sha256"] and frame["external_calls"]==1,"matcher source binding")
    lines = control(raw.decode("ascii"))
    order = traversal(lines)
    maker_lookup()
    contracts(lines)
    encoding()
    asks = request(project,lines)
    reply = response(project,lines)
    quotes = quote(project,lines)
    combine(reply,quotes)
    reports = [asks,reply[0],quotes[0]]
    return dict(targets=[ASK,GOOD],scope=__doc__,contracts=reports,
                selectors={"23":dict(source_sha256=digest,contracts=reports,order=order)},
                formal_equivalence=False,whole_call_admission=False)
