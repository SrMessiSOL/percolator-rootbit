"""TradeOp23. The generated request, response and fills on the same wire.

The two passes use the same ordered markets and instruction. At the
protocol boundary check both directions of the reply and quote guards,
including the taker's reduce-only test. The sufficient side uses the
projection of MatcherAnswers for an arbitrary result of the specified
call. It uses liveness on *all* AfterCall states to exclude a resize, and
the two length views of the runtime. Verify the selected matcher policy
and the default policy's extra owner comparison on the same inputs.

Assume the decoded ABI and source control semantics of current_answers,
Sane position encoding, Passed and the preceding lookup, slot allocation
and freshness proofs. Accepts and AfterCall are projected onto this single
writer, not implementations of VM memory or a proof that a handler meets
its promise. Fits supplies the reduction bounds only on the sufficient
side. Other preflight, economic, settlement and history obligations are
separate. No whole-call success or compiled execution is inferred.
"""
from hashlib import sha256
import inspect
import json
from types import SimpleNamespace

import z3 as z
from rb import compiler, ir, owner_call
from rb.language import Program
from backing_invariants import MAX, WIDE, prove, require, words
from current_answers import (ASK, GOOD, ZERO, Resume, contracts, control, encoding,
                             maker_lookup, scalar, traversal)
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_offer_witness import native
from current_trading import block
from source_offer import PINS

WORKS = "TradeOp23.AnsweredTradesWork"
MAGIC = int.from_bytes(b"MRET","little")


def fill23(market,buys,only_reduce,qty,price):
    """TradeOp23.fillsAt with a nonzero wire flag interpreted as true."""
    return dict(market=market,buys=buys,qty=qty,price=price,
                buyer_only=z.If(z.And(buys!=0,only_reduce!=0),1,0),
                seller_only=z.If(z.And(buys==0,only_reduce!=0),1,0))


class KeyBranches:
    """Observe the loads and exits emitted by Compiler.compare_keys."""
    def __init__(self):
        self.reg = {}
        self.tests = []

    def label(self):
        return "unequal"

    def load(self,register,base,offset):
        self.reg[register] = (base,offset)

    def branch(self,op,x,y,dest,reg=False):
        require(reg and op=="!=","unexpected comparison lowering")
        self.tests.append((self.reg[x],self.reg[y],dest))


class ResumeWords(Resume):
    def compare_keys(self,left,right,error):
        trace = KeyBranches()
        compiler.Compiler.compare_keys(trace,left,right,error)
        require(trace.tests==[(("context",40+i),("matcher_program",8+i),error)
                              for i in range(0,32,8)],"owner equality must check all four words")
        super().compare_keys(left,right,error)


def context(project,lines):
    # The owner's address is a 32-byte ABI key. Check injectivity of
    # adjoining the next little-endian word, including the top word.
    lo,hi,other_lo,other_hi = z.Ints("lo hi other_lo other_hi")
    for k in (64,128,192):
        base = 2**k
        prove(ASK+" owner comparison "+str(k),
              z.And(words(hi,other_hi),0<=lo,lo<base,0<=other_lo,other_lo<base),
              (lo+base*hi==other_lo+base*other_hi)==z.And(lo==other_lo,hi==other_hi))

    previous,code,header,echo,rent,length,reported = z.Ints(
        "old_nonce result_code header echo new_rent post_size info_size")
    matcher,owner = z.Ints("matcher returned_owner")
    target = SimpleNamespace(name="matcher_program")
    writer = SimpleNamespace(name="context",minimum=144)
    bound = (target.name,writer.name)
    require("check_owner(c, target, writer)" in inspect.getsource(owner_call.prepare),
            "owner comparison before invocation")
    old_owner = z.Int('original_owner')
    pre = ResumeWords(matcher,old_owner,length,reported)
    pre.owner_reply = bound
    owner_call.check_owner(pre,target,writer)
    require(len(pre.guards)==1,"missing initial owner check")

    def comparisons(setting):
        stage = ResumeWords(matcher,owner,length,reported)
        if setting is not None:
            stage.owner_reply = setting
        owner_call.resume(stage,target,writer,0)
        require(len(stage.guards)==(2 if setting==bound else 3),"owner reply policy")
        return z.And(*stage.guards)

    selected = comparisons(bound)
    default = comparisons(None)
    unrelated = comparisons(("other","context"))
    before = [s.replace("context.nonce","previous").replace("nonce","calc1")
              for s in lines[41:45]]
    after = [s.replace("context.nonce","echo").replace("context.header","header")
             .replace("context.lamports","rent").replace("nonce","calc1") for s in lines[969:972]]
    p = block(before+after,dict(previous=previous,echo=echo,header=header,rent=rent))
    typed = z.And(words(previous,code,header,echo,rent,length,reported),
                  0<=matcher,matcher<2**256,0<=owner,owner<2**256)
    gate = z.And(code==0,selected,p.ok)
    strict = z.And(code==0,default,p.ok)
    number = z.If(previous==MAX,0,previous+1)
    good = z.And(length>=144,header%2**32==MAGIC,header/2**32==0,echo==number)
    prove(ASK+" owner before the call and default resume",typed,
          z.And(pre.guards[0]==(old_owner==matcher),unrelated==default,
                default==z.And(owner==matcher,selected)))
    prove(GOOD+" invocation and reply with one nonce",typed,
          z.And(p[1]==number,p[1]!=previous,
                gate==z.And(code==0,reported==length,rent>0,good)))
    fields = dict(header=header,echo=echo,rent=rent,length=length)
    # The mode is a compiler choice. Compare the same Rootbit contract
    # against both actual lowerings, with arbitrary return words.
    mode = z.Int("compiler_default")
    args = dict(previous=previous,result=code,reported=reported,matcher=matcher,
                returned_owner=owner,check_owner=mode)
    contract = native(project,"answered_context",5,args,fields,fields,
                      z.And(typed,0<=mode,mode<=1),z.If(mode==1,strict,gate),
                      WORKS+" compiler resume and answer")

    # TransactionHandlerCall.Accepts and Runtime.cpiLensAgree. The first
    # account is the sole writable one, owned by the matcher before the
    # call. The prior serialized and info lengths both equal old by
    # Presents. The lamport balance therefore has only one summand.
    old,prior_rent = z.Ints("old_length prior_rent")
    agrees = z.Or(reported==length,z.And(reported==old,length==old))
    accepts = z.And(typed,old_owner==matcher,words(old,prior_rent),old>=144,prior_rent>0,
                    code==0,agrees,rent==prior_rent)
    # TransactionHandlerAccepted.Answered forces the writer snapshot
    # only at the old length. For a resized account the otherwise same
    # chain without this account is an AfterCall too. Its lamports are
    # zero. Instantiate the universal liveness clause on both chains,
    # as in TradeWithMatcherAnswers.size_fits.
    def possible_rent(value):
        return z.Implies(length==old,value==rent)

    live = z.And(*(z.Implies(possible_rent(value),value!=0) for value in (rent,ZERO)))
    candidate = z.Int("candidate_rent")
    prove(WORKS+" liveness forces an unchanged length",accepts,
          z.And(live==(length==old),reported==length,
                z.Implies(z.And(live,possible_rent(candidate)),candidate>0)))
    answer = z.And(accepts,live,good)
    prove(WORKS+" arbitrary answer through resume",answer,
          z.And(length==old,reported==old,gate,strict==(owner==matcher)))
    prove(WORKS+" nonce rollover",z.And(answer,previous==MAX,owner==matcher),
          z.And(gate,echo==0))
    prove(WORKS+" same reply under writer reassignment",
          z.And(answer,owner!=matcher),z.And(gate,z.Not(strict)))
    return SimpleNamespace(typed=typed,gate=gate,answer=answer,good=good,strict=strict,
                           same=owner==matcher,contract=contract,
                           header=header,echo=echo,number=p[1],length=length)


def wire(lines):
    # Bind every token of the filter permutation to an actual wire read.
    require(lines[5]=="account buyer signer" and
            lines[19:22]==["require bid.holder == buyer.key else 51",
                            "require ask.holder != buyer.key else 35",
                            "require is_zero(ask, 72, 32) == 0 else 35"]
            and lines[25]=="require wire_len() >= 1 + len(trade_books) * 18 else 50",
            "taker signature, maker choice or wire size")
    require(lines[110]=="for market_index in 0..len(trade_books)"
            and lines[973]=="for fill_index in 0..len(trade_books)"
            and lines[115:119]==[
                "let leg_onlyReduce:u64 = wire8(1 + market_index * 18)",
                "let leg_buys:u64 = wire8(1 + market_index * 18 + 1)",
                "let leg_qty:u64 = wire64(1 + market_index * 18 + 2)",
                "let leg_limit:u64 = wire64(1 + market_index * 18 + 10)"],"order decoding")
    require(lines[120:123]==["var idx1:u64 = 8","for search in 0..8",
                             "let at_row:u64 = 136 + search * 96"] and lines[132:142]==[
            "if load8(ask, at_row) != 0","if load64(ask, at_row + 8) == market.number",
            "if idx1 == 8","require key_matches(ask, at_row + 16, market) == 1 else 35",
            "idx1 = search","covered1 = covered1 + 1","end","end","end","done"],
            "maker lookup must use the first occupied match")
    for role,start in (("bid",1021),("ask",1032)):
        offset = "offset0" if role=="bid" else "offset1"
        require(lines[start:start+5]==[
            f"store64(tail({role}), {offset} + 8, market.number)",
            *(f"store64(tail({role}), {offset} + {16+8*i}, key_word(market, {i}))"
              for i in range(4))],"market identity of the selected fill")
    n,i,size = z.Ints("passed_count wire_index instruction_size")
    prove(ASK+" complete instruction record",z.And(words(n,i,size),i<n,n<=16,1+18*n<=size),
          z.And(1+18*i+10+8<=size,1+18*i+10+8==1+18*(i+1)))
    # The certificate contains every filter mask for every input length,
    # including an empty remaining group and more than eight selections.
    return traversal(lines)


def positions(lines):
    # Both conversions use exactly the same cut-side quotient. contracts()
    # proves its checked width, and identifies the selected maker operands
    # using the initial, unmodified portfolio. Here the taker's selection
    # is in the opposite direction to its order.
    contracts(lines)
    x,c,d = z.Ints("opposing_units opposing_oi opposing_basis")
    maker = scalar(lines[818:828],{14:x,9:c,13:d})
    taker = scalar(lines[1183:1193],{22:x,20:c,21:d})
    require(z.eq(maker[18],taker[26]) and z.eq(maker.ok,taker.ok),
            "different maker and taker conversion")
    # The real-arithmetic width lemma in contracts supplies these bounds
    # at x*c and floor(x*c/d) on the cut branch. Discharge every actual
    # source guard, including the checked multiplication and downcast.
    product,quotient = z.Ints("wide_units conversion_floor")
    product_expr = z.simplify(x*c)
    require(z.eq(maker[16],z.simplify(product_expr/d)),"unexpected conversion floor")
    guards = z.substitute(maker.ok,(maker[16],quotient),(product_expr,product))
    prove(WORKS+" conversion guards at the bounded product and floor",
          z.And(words(x,c,d,quotient),0<=product,product<=WIDE),guards)
    buys,header,units = z.Ints("fill_buys taker_header taker_units")
    side = (header/256)%256
    sane = z.And(words(header,units,buys),buys<256,side<=2,(side==0)==(units==0))
    require(lines[1072:1074]==["let step_read_25:u64 = load64(bid, step_row_0 + 0)",
                              "let step_read_26:u64 = load64(bid, step_row_0 + 48)"]
            and lines[1047:1053]==[f"let step_read_{i}:u64 = market.{name}" for i,name in
                    enumerate(("kLong","oiLong","rawBasisLong","kShort","oiShort","rawBasisShort"))],
            "taker position or conversion operands")
    read = block([s.replace("step_fn0_calc","calc") for s in lines[1079:1093]],
                 dict(step_read_25=header,step_read_26=units))
    market = z.IntVector("side_operand",6)
    env = {f"step_read_{i}":v for i,v in enumerate(market)}
    leg = scalar(lines[1155:1183],dict(env,leg_buys=buys,
                                        step_fn0_calc5=read[5],step_fn0_calc8=read[8]))
    opposing = z.If(buys!=0,2,1)
    prove(WORKS+" reduce-only uses the opposing position",z.And(sane,words(*market)),
          z.And(read.ok,leg.ok,leg[22]==z.If(side==opposing,units,0),
                leg[20]==z.If(buys!=0,market[4],market[1]),
                leg[21]==z.If(buys!=0,market[5],market[2])))
    # No units on the selected side yields no contracts, even if its
    # basis exceeds open interest and the other side is occupied.
    zero = scalar(lines[1183:1193],{22:ZERO,20:c,21:d})
    prove(WORKS+" absent opposing position",words(c,d),z.And(zero.ok,zero[26]==0),"QF_NIA")


def request_row(lines):
    # The generated request writes all six words in sequence. Evaluate
    # the flag and band fragments with the very same positional reads as
    # the conversion. At the cut the sixth word is the output of calc18,
    # whose operands and quotient were verified in positions().
    header,raw,buys,qty,number,mark,im,mm,packed,now,last,age,limit = z.Ints(
        "ask_header ask_units buys requested market_id mark im mm packed now last age limit")
    side = (header/256)%256
    read = scalar(lines[239:253],dict(read_27=header,read_28=raw))
    operands = z.IntVector("maker_operand",6)
    env = {f"read_{i+2}":v for i,v in enumerate(operands)}
    sel = block([s.replace("request_calc","calc") for s in lines[780:818]],
                dict(env,fn1_calc5=read[5],fn1_calc8=read[8]))
    held = scalar(lines[818:828],{14:sel[14],9:sel[9],13:sel[13]})
    p = block([lines[779],*[s.replace("request_calc","calc") for s in lines[828:896]]],
              dict(leg_limit=limit,read_14=im,read_15=mm,read_17=packed,st_slot=now,
                   read_18=last,read_19=age,read_13=mark,leg_buys=buys,
                   fn1_calc5=read[5],fn1_calc8=read[8]))
    dom = z.And(words(header,raw,buys,qty,number,mark,im,mm,packed,now,last,age,limit,*operands),
                buys<256,side<=2,(side==0)==(raw==0),qty>0,limit>0,mm<=im)
    young = z.And(packed/2**32%256==0,mark>0,now<=last+age)
    flags = z.If(buys!=0,1,0)+z.If(young,0,256)+65536*side
    values = dict(request_calc40=p[40],read_8=number,leg_qty=qty,read_13=mark,
                  request_calc34=p[34],request_calc18=held[18])
    first = tuple(values[s.split(" = ")[1]] for s in lines[898:904])
    require(len(first)==6 and z.eq(first[5],held[18]),"maker amount handoff")
    prove(ASK+" six words from the same position",dom,
          z.And(read.ok,sel.ok,*p.flags,p.ok,first[0]==flags,first[1]==number,
                first[2]==qty,first[3]==mark,first[4]==im-mm,first[0]%256==z.If(buys!=0,1,0)))
    return first,buys,limit


def row(project,lines):
    request,buys,limit = request_row(lines)
    j,count,only,price,size,held = z.Ints("cursor count only_reduce quoted_price quoted_size opposing")
    number,qty,mark = request[1:4]
    market,status = z.Ints("market_key market_status")
    domain = z.And(words(j,count,only,price,size,held,buys,qty,limit,mark,number,status),
                   j<=count,count<=8,buys<256,only<256,status<256,0<=market,market<2**256)
    # At this row the request cursor equals the answer cursor; offered
    # during preflight is the rank before the row. After CPI it is count.
    require(lines[1115:1117]==["let step_fn2_calc2:u64 = step_read_17 / 4294967296",
                                "let step_fn2_calc3:u64 = step_fn2_calc2 % 256"] and
            lines[1064]==lines[166].replace("read_17","step_read_17"),"market status input")
    p = scalar([lines[779],lines[896].replace("offered","consumed"),lines[979],*lines[1145:1155],
                *lines[1155:1159],*lines[1193:1264],*lines[1348:1354]],
               dict(leg_buys=buys,leg_onlyReduce=only,leg_limit=limit,leg_qty=qty,
                    consumed=j,offered=count,quote_price=price,quote_size=size,
                    step_read_13=mark) | {3:status,26:held})
    prove(GOOD+" source flags",domain,z.And(*p.flags))
    selected = qty!=0
    source = z.Implies(selected,p.ok)
    good = z.And(0<size,size<=qty,0<price,price<=10**12,
                 z.If(buys!=0,price<=limit,limit<=price))
    fits = z.Implies(only!=0,size<=held)
    audit = z.Implies(selected,z.And(j<count,limit>0,mark>0,status<=1,good,fits))
    fill = fill23(market,buys,only,size,price)
    direction = p[48]
    buyer = z.If(z.And(direction==1,only!=0),1,0)
    seller = z.If(z.And(direction==0,only!=0),1,0)
    same = z.And(direction==z.If(fill["buys"]!=0,1,0),buyer==fill["buyer_only"],
                 seller==fill["seller_only"],p[64]==fill["price"],fill["qty"]==size)
    prove(WORKS+" filtered row iff quote and reduce conditions",domain,
          z.And(source==audit,z.Implies(z.And(source,selected),same)))
    # TradeWords.Fill.Fits compares signed positions. Neither order size
    # nor maker holdings are a substitute for the actual partial fill.
    pos = z.Int("signed_taker")
    opposite = z.If(buys!=0,z.If(pos<0,-pos,0),z.If(pos>0,pos,0))
    signed = z.And(z.Implies(fill["buyer_only"]!=0,pos<=-size),
                   z.Implies(fill["seller_only"]!=0,size<=pos))
    prove(WORKS+" signed Fits for the selected quote",z.And(domain,size>0,held==opposite),
          fits==signed)

    def active(v):
        return z.If(selected,v,0)

    after = dict(cursor=j+active(1),request_at=active(16+48*j),quote_at=active(16+16*j),
                 quantity=active(size),price=active(p[64]),direction=active(direction),
                 buyer_only=active(buyer),seller_only=active(seller))
    before = dict.fromkeys(after,ZERO)
    before["cursor"] = j
    args = dict(offered=count,requested=qty,buys=buys,only_reduce=only,limit=limit,mark=mark,status=status,
                quoted_size=size,quoted_price=price,opposing=held)
    proof = native(project,"answered_row",6,args,before,after,domain,source,
                   WORKS+" selected or skipped record")
    prove(WORKS+" empty order after the eighth quote",
          z.And(domain,qty==0,j==8,limit==0),z.And(source,after["cursor"]==8))
    return SimpleNamespace(contract=proof,variables=(j,count,market,buys,only,qty,limit,mark,status,
                           price,size,held),gate=source,good=good,fits=fits,same=same,
                           cursor=after["cursor"])


def compose(ctx,step):
    # After filter/zipIdx, rank j is the j-th positive wire order in both
    # passes. The same post-call prefix determines every price and size.
    # Unused answer bytes and both order flags remain arbitrary.
    count = z.Int("wire_positive_count")
    response = [ctx.header,ctx.echo,*z.IntVector("response_data",16)]
    domain = [ctx.typed,words(count,*response),count<=8]
    admits,good,fits,outputs,orders = [],[],[],[],[]
    for i in range(8):
        market,buys,only,qty,limit,mark,status,opposite = z.IntVector("order"+str(i),8)
        price,size = response[2+2*i:4+2*i]
        active = i<count
        inputs = (z.IntVal(i),count,market,buys,only,qty,limit,mark,status,price,size,opposite)
        replacements = tuple(zip(step.variables,inputs,strict=True))
        domain.append(z.Implies(active,z.And(words(*inputs[3:]),0<=market,market<2**256,
                      qty>0,buys<256,only<256)))
        orders.append(z.Implies(active,z.And(limit>0,mark>0,status<=1)))
        admits.append(z.Implies(active,z.substitute(step.gate,*replacements)))
        good.append(z.Implies(active,z.substitute(step.good,*replacements)))
        fits.append(z.Implies(active,z.substitute(step.fits,*replacements)))
        outputs.append(z.Implies(active,z.And(
            z.substitute(step.same,*replacements),z.substitute(step.cursor,*replacements)==i+1,
            16+16*(i+1)<=ctx.length,16+48*(i+1)<=16+48*count)))

    success = z.And(ctx.gate,*admits)
    delivered = z.And(ctx.good,ctx.echo==ctx.number,*good,*outputs)
    prove(GOOD+" all quote guards on one response",z.And(*domain,success),delivered)
    # For any result of the sole CPI satisfying the matcher promise,
    # CanTrade on these exact fills entails Fits on their reduction flags.
    # No constraints on market cash or margins enter this protocol claim.
    answers = z.And(*domain,*orders,ctx.answer,*good,*fits)
    prove(WORKS+" resume and all quote guards for arbitrary AfterCall",
          answers,z.And(success,delivered,ctx.strict==ctx.same))
    for n in range(9):
        prove(WORKS+" feasible reply of length "+str(n),z.And(answers,count==n,z.Not(ctx.same)),
              z.And(ctx.gate,z.Not(ctx.strict)))


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    row23 = json.loads((project/"inventory.json").read_bytes())["selectors"]["23"]
    verify_image(build,(project/"program.elf").read_bytes())
    raw = (project/row23["output"]).read_bytes()
    digest = sha256(raw).hexdigest()
    frame = history["selectors"]["23"]
    require(build["owner_reply"]=={"23":["matcher_program","context"]} and
            build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER and row23["generated"] and
            digest==PINS[23][1]==row23["source_sha256"]==build["bindings"]["23"]["source"]==
            frame["source_sha256"] and frame["external_calls"]==1,"matcher build and policy")
    source = raw.decode("ascii")
    owner_call.reply_policy(Program(ir.encode(source)),tuple(build["owner_reply"]["23"]))
    lines = control(source)
    order = wire(lines)
    maker_lookup()
    encoding()
    positions(lines)
    ctx = context(project,lines)
    step = row(project,lines)
    compose(ctx,step)
    reports = [ctx.contract,step.contract]
    return dict(targets=[ASK,GOOD,WORKS],scope=__doc__,contracts=reports,
                selectors={"23":dict(source_sha256=digest,contracts=reports,order=order)},
                owner_reply=build["owner_reply"],default_rechecks_owner=True,
                same_wire_and_answer=True,whole_call_admission=False,formal_equivalence=False)
