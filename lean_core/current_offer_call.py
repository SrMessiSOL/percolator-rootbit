"""Conditional OfferCall admission for generated selectors 11, 15 and 23.

Check both directions at the entry, traversal and callback boundaries
against independent Rootbit contracts. The domain of each visit includes
rejected values. The linked guard machine shares one partial
source state and halts on rejection. The composition assumes the fixed ABI loader (including
signer, distinctness, group and owner checks), sequential source semantics,
stable wire bytes, correct bounded reads, keys and writes, and callbacks
supplying their actual numeric intermediates. In particular, conversions,
margins, settlement, funding and carry calculations do not all execute in
one symbolic model. External return data and the CPI result are inputs.
Assume invocation preserves Core accounts. No claim of unconditional
end-to-end admission on raw calls, first errors, execution or history.
"""
from hashlib import sha256
import json
import re

import z3 as z

import offer_call_execution as execution

from backing_invariants import MAX, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_trading import block, chunk
from rootbit_observations import observations
from source_offer import PINS, shape, lemmas

ZERO = z.IntVal(0)


def bits(*items):
    return z.And(*(z.And(0<=x,x<256) for x in items))


def keys(*items):
    return z.And(*(z.And(0<=x,x<2**256) for x in items))


def fragment(lines,inputs):
    return execution.remember(block([re.sub(r" else \d+$"," else 34",s) for s in lines],inputs),lines)


def compare(project,name,count,args,before,domain,accepted,label,after=None,key=ZERO):
    # No output, callback-success bit or acceptance condition is assumed
    # by the admission comparison. Check outputs separately on success.
    def fields(data):
        return {"balances."+k:v for k,v in data.items()}
    report = observations(project,name,count,{"balances.key":key,**args,**fields(before)},
        fields(before if after is None else after),None,z.And(domain,accepted),label,
        admission=(domain,accepted))
    execution.proved(accepted,report)
    return report


def entry(project,tag,lines):
    group = "takeover_books" if tag==15 else "trade_books"
    a,b,signer = ("taker","loser","owner") if tag==15 else ("bid","ask","buyer")
    start = lines.index(f"require tag == {tag} else 50")
    stop, = [i for i,s in enumerate(lines) if s.startswith("require wire_len()")]
    # Only names of the decoded fields change. The predicate order and
    # arithmetic of the actual prefix come from the emitted handler.
    aliases = {f"len({group})":"markets","wire_len()":"byte_count",
        f"data_len({a})":"left_bytes",f"data_len({b})":"right_bytes",
        a+".marker":"left_marker",b+".marker":"right_marker","dex.marker":"marker",
        a+".exchange":"left_dex",b+".exchange":"right_dex","dex.key":"dex_key",
        a+".holder":"holder",b+".holder":"other",signer+".key":"authority",
        "seller.key":"peer","is_zero(ask, 72, 32)":"is_empty","ask.matcher":"matcher",
        "context.key":"context_key","context.owner":"context_owner",
        "matcher_program.key":"matcher_program","context.lamports":"context_rent"}
    body = []
    for line in lines[start:stop+1]:
        for old,new in aliases.items():
            line = line.replace(old,new)
        body.append(line)
    names = ("tag byte_count markets marker left_bytes right_bytes left_marker right_marker "
             "left_dex right_dex authority peer context_key context_owner matcher_program context_rent "
             "holder other matcher dex_key")
    x = dict(zip(names.split(),z.Ints(names),strict=True))
    p = fragment(body,{**x,"is_empty":z.If(x["matcher"]==0,1,0)})
    domain = z.And(bits(x["tag"]),words(x["byte_count"],x["markets"],x["left_bytes"],
        x["right_bytes"],x["context_rent"]),x["markets"]<=16,
        *(z.And(0<=x[k],x[k]<2**32) for k in ("marker","left_marker","right_marker")),
        keys(*(x[k] for k in names.split()[8:])))
    key = x.pop("dex_key")
    fields = {k:x.pop(k) for k in ("holder","other","matcher")}
    return compare(project,"offer_call_entry",4,dict(operation=z.IntVal(tag),null_key=ZERO,**x),
                   fields,domain,p.ok,f"Offer {tag} fixed roles and wire",key=key)


def traversal(project,tag,lines):
    # shape() checks both eight-row loops, their priority and key guards,
    # all touched-row stores, slot encoding, coverage and the wire stride.
    prefix = f"Offer {tag} "
    idx,used,number,row,market,key,hit,free = z.Ints("i used number row market key hit free")
    domain = z.And(words(idx,number,row,hit,free),bits(used),keys(market,key),
                   idx<8,hit<=8,free<=8)
    found = z.And(used!=0,row==number,hit==8)
    event = z.Implies(found,key==market)
    state = dict(first=hit,spare=free)
    next_row = dict(first=z.If(found,idx,hit),spare=z.If(z.And(used==0,free==8),idx,free))
    contracts = [compare(project,"offer_call_scan",2,
        dict(index=idx,occupied=used,number=number,row_number=row,row_key=key),
        state,domain,event,prefix+"first hit and free slot",next_row,market)]
    place = z.If(hit==8,free,hit)
    tail = place*96
    valid = z.And(place<8,tail<=672,tail%96==0)
    contracts.append(compare(project,"offer_call_select",1,state,dict(position=ZERO),
        z.And(words(hit,free),hit<=8,free<=8),valid,prefix+"placement",
        dict(position=place)))
    marker,dex,prior,count,qty = z.Ints("marker dex prior count qty")
    first = lines.index("require market.marker == 1347701581 else 32")
    guards = [s.replace("market.","").replace("dex.key","dex") for s in lines[first:first+3]]
    guards.append("if qty != 0")
    guards += [lines[lines.index("require offered < 8 else 35")],"end"]
    p = fragment(guards,dict(marker=marker,dex=dex,exchange=key,number=number,last_id=prior,
                              qty=qty,offered=count))
    contracts.append(compare(project,"offer_call_market",2,
        dict(market_dex=key,marker=marker,number=number,quantity=qty),
        dict(previous=prior,offered=count),z.And(words(marker,prior,count,qty,number),
             marker<2**32,count<=8,keys(key,dex)),p.ok,prefix+"ordered visit",
        dict(previous=number,offered=count+z.If(qty!=0,1,0)),dex))
    x,y,l,r = z.Ints("covered0 covered1 used0 used1")
    at = lines.index("require covered0 == used0 else 35")
    p = fragment(lines[at:at+2],dict(covered0=x,covered1=y,used0=l,used1=r))
    contracts.append(compare(project,"offer_call_cover",2,dict(left_hits=x,right_hits=y),
        dict(left_used=l,right_used=r),z.And(words(x,y,l,r),x<=16,y<=16,l<=8,r<=8),
        p.ok,prefix+"table coverage"))
    return contracts


def arithmetic(project,tag,lines):
    # Classify every explicit arithmetic guard, including callback guards
    # outside the economic slices below. Verify each schema for arbitrary
    # operands, before filtering by reachability in the surrounding branch.
    groups = {i:[] for i in (1,2,3,4)}
    for i,line in enumerate(lines):
        if not line.startswith("require ") or not line.endswith(" else 34"):
            continue
        patterns = (fr"(\w+) <= {MAX} - (\w+)",r"(\w+) >= (\w+)",
                    r"(\w+) != 0",fr"(\w+) <= u128\({MAX}\)")
        matches = [n for n,pattern in enumerate(patterns,1)
                   if re.fullmatch("require "+pattern+" else 34",line)]
        n, = matches
        groups[n].append(i+1)
        if n==4:
            value = line.split()[1]
            require(lines[i-1].startswith(f"let {value}:u128 = ") and
                    lines[i+1].endswith(f":u64 = u64({value})"), "wide narrowing site")
    left,right = z.Ints("left right")
    domain = words(left,right)
    result = []
    for op,accepted,new in ((1,left<=MAX-right,left+right),(2,left>=right,left-right),
                            (3,right!=0,left)):
        result.append(compare(project,"offer_call_math",0,
             dict(operation=z.IntVal(op),operand=right),dict(value=left),domain,accepted,
             f"Offer {tag} checked arithmetic {op}",dict(value=new)))
    value = left+(MAX+1)*right
    result.append(compare(project,"offer_call_wide",2,dict(low=left,high=right),dict(value=ZERO),
        domain,value<=MAX,f"Offer {tag} narrowing",dict(value=value)))
    return result,groups


def conversions(project,tag,lines):
    # Zero-based source coordinates of the wide divisions, fixed by digest.
    # Each block reads side OI/basis and the position's raw units. Preserve
    # floor versus ceiling in the inspected expression. Compare both branches
    # for *any* 128-bit quotient, including an out-of-word result. Since all
    # inputs fit u64, even the biased product fits u128 for a positive divisor.
    require(MAX*MAX+(MAX-1)<2**128,"wide room")
    ask = {11:(331,495),15:(251,415),23:(308,553)}[tag]
    up = {11:(2397,2541),15:(2825,2969),23:(2792,2936)}[tag]
    down = {11:(914,928,964,974),15:(1105,1552,1562),23:(823,1188,1359,1369)}[tag]
    opening = {11:(1644,1714),15:(2194,2264),23:(2039,2109)}[tag]
    closing = tuple(i+10 for i in opening) + ((1432,) if tag==15 else ())
    contracts = []
    for i in (*ask,*up,*down,*opening,*closing):
        prefix = "fn2_calc" if i in ask else "request_calc" if i==823 and tag==23 else None
        data = [s.replace(prefix,"calc") for s in lines] if prefix else lines
        m = re.fullmatch(r"let calc(\d+):u128 = \(?u128\((\w+)\) \* u128\((\w+)\).* / u128\((\w+)\)",data[i])
        require(m is not None,"conversion site "+str(i))
        n,x,y,d = int(m[1]),m[2],m[3],m[4]
        product = f"u128({x}) * u128({y})"
        if i in (*ask,*up,*closing):
            product = f"({product} + u128({d} - 1))"
        require(data[i]==f"let calc{n}:u128 = {product} / u128({d})" and
                data[i-1]==f"require {d} != 0 else 34","conversion operands")
        body = data[i-5:i+5]
        body[5] = f"let calc{n}:u128 = supplied"
        amount,held,raw,basis,oi,low,high = z.Ints("amount held raw basis oi low high")
        env = {"supplied":low+(MAX+1)*high}
        args = dict(low=low,high=high,side_basis=basis,side_oi=oi,raw=raw)
        if i in (*opening,*closing):
            env.update({x:amount,y:basis,d:oi})
            name = "offer_call_basis"
            args.update(closing=z.IntVal(int(i in closing)),amount=amount,held=held)
            if i in closing:
                test = re.fullmatch(fr"if {x} == (\w+)",body[1])
                require(test is not None,"full close")
                env[test[1]] = held
                env[body[2].split()[-1]] = raw
            else:
                body = data[i-14:i-5]+body
        else:
            env.update({x:raw,y:oi,d:basis})
            name = "offer_call_units"
            flag = re.fullmatch(r"if calc(\d+) == 1",body[1])
            if flag:
                body = chunk(data,int(flag[1]),4)+body
        p = fragment(body,env)
        contracts.append(compare(project,name,0,args,dict(units=ZERO),
            words(amount,held,raw,basis,oi,low,high),p.ok,
            f"Offer {tag} conversion at line {i+1}",dict(units=p[n+2])))
    return contracts


def settled(project,tag,lines):
    # The two ask callbacks use different SSA indices and visit order.
    groups = {11:((424,99,0),(588,147,1)),15:((344,40,0),(508,88,1)),
              23:((401,40,1),(646,147,0))}
    result = []
    for at,first,role in groups[tag]:
        basis,index,mm,im,entry,m,n,lock,cash = z.Ints(
            "raw index maintenance initial entry cached_mm cached_im held capital")
        env = {first-31:basis,first-36:index,first-11:mm,first-1:im,
               f"read_{22+7*role}":entry,f"read_{24+7*role}":m,
               f"read_{25+7*role}":n,f"read_{26+7*role}":lock,f"read_{role}":cash}
        p = fragment([s.replace("fn2_calc","calc") for s in lines[at:at+16]],env)
        result.append(compare(project,"offer_call_settled",3,
              dict(capital=cash,units=basis,index_value=index,maintenance=mm,initial=im),
              dict(entry_value=entry,mm=m,im=n,locked=lock),words(*env.values()),p.ok,
              f"Offer {tag} settled position {role}"))
    return result


def direct(project,lines):
    qty,price,mark,short,long,l,r = z.Ints("qty price mark short long left right")
    p = fragment([lines[904],*lines[933:959],lines[979]],
        {"leg_price":price,"leg_qty":qty,"step_read_13":mark,22:short,26:long,
         "leg_buyerOnly":l,"leg_sellerOnly":r})
    return compare(project,"direct_fill",2,dict(order_price=price,mark=mark,quantity=qty,
        buyer_only=l,seller_only=r,buyer_short=short,seller_long=long),
        dict(effective=ZERO),z.And(words(qty,price,mark,short,long),bits(l,r)),p.ok,
        "Offer 11 direct order",dict(effective=p[36]))


def matcher(project,lines):
    # Check all six fields and the request framing before admitting any
    # response. The SVM status is a raw external word. Zero continues.
    ordered = []
    for i in range(8):
        at = 897+8*i
        row = ["request_calc40","read_8","leg_qty","read_13","request_calc34","request_calc18"]
        ordered += [f"offer{i}_{j}" for j in range(6)]
        require(lines[at:at+8]==[f"if offered == {i}",
            *(f"offer{i}_{j} = {x}" for j,x in enumerate(row)),"end"],"matcher row")
    require(lines[966:969]==["let head:u64 = 2 + offered * 256","let words:u64 = offered * 6",
            "invoke(owner_program(matcher_program, context, ask.matcher), [write(context), "
            "read(ask), read(instructions)], [u64(head), u64(nonce), prefix_words(words, "+
            ", ".join(ordered)+")])"],"matcher call frame")
    limit,im,mm,meta,slot,last,age,mark,long,short,buys = z.Ints(
        "limit initial maintenance status_word slot last age mark long short buys")
    env = dict(leg_limit=limit,read_14=im,read_15=mm,read_17=meta,st_slot=slot,read_18=last,
               read_19=age,read_13=mark,fn1_calc5=long,fn1_calc8=short,leg_buys=buys)
    q = fragment([lines[779],*[s.replace("request_calc","calc") for s in lines[828:896]]],env)
    data = words(*env.values())
    fresh = z.And((meta/2**32)%256==0,mark>0,slot<=last+age)
    side = z.If(long>0,1,z.If(short>0,2,0))
    prove("Offer 23 request flags",data,z.And(*q.flags))
    prove("Offer 23 request side, freshness, direction",data,
          z.And(q.ok==z.And(limit>0,im>=mm),
                q[40]==z.If(buys>0,1,0)+z.If(fresh,0,256)+side*65536))
    results = [compare(project,"offer_call_request",2,
        dict(order_limit=limit,initial=im,maintenance=mm),dict(spread=ZERO),data,q.ok,
        "Offer 23 request spread",dict(spread=q[34]))]

    previous,echo,header,rent,code = z.Ints("previous echo header rent result_code")
    prefix = [s.replace("context.nonce","previous").replace("nonce","calc1") for s in lines[41:45]]
    reply = [s.replace("context.nonce","echo").replace("context.header","header")
              .replace("context.lamports","rent").replace("nonce","calc1") for s in lines[969:972]]
    p = fragment(prefix+reply,dict(previous=previous,echo=echo,header=header,rent=rent))
    results.append(compare(project,"offer_call_answer",2,dict(previous=previous,rent=rent,
        return_code=code),dict(header=header,echo=echo),words(previous,echo,header,rent,code),
        z.And(code==0,p.ok),"Offer 23 external return and reply"))
    consumed,offered = z.Ints("consumed offered")
    for finish,at in enumerate((979,3459)):
        p = fragment([lines[at]],dict(consumed=consumed,offered=offered))
        results.append(compare(project,"offer_call_cursor",1,
            dict(finish=z.IntVal(finish),offered=offered),dict(consumed=consumed),
            z.And(words(consumed,offered),consumed<=8,offered<=8),p.ok,
            "Offer 23 answer cursor "+str(finish),dict(consumed=consumed+1-finish)))
    only,qty,size,price,held = z.Ints("only qty size price held")
    env = {"leg_buys":buys,"leg_onlyReduce":only,"leg_qty":qty,
           "leg_limit":limit,"quote_size":size,"quote_price":price,26:held}
    p = fragment([lines[779],*lines[1155:1159],*lines[1193:1264],lines[1374]],env)
    data = z.And(words(*env.values()),bits(buys,only))
    prove("Offer 23 quote flags",data,z.And(*p.flags))
    results.append(compare(project,"offer_call_quote",4,dict(buys=buys,reduce_only=only,
        requested=qty,bound_price=limit,held=held),dict(quantity=size,price=price),
        data,p.ok,"Offer 23 quoted fill"))
    return results


def movement(project,tag,lines):
    mark,price,qty,closed,opened,room,status = z.Ints("mark price qty closed opened room status")
    domain = z.And(words(mark,price,qty,closed,opened,room),bits(status))
    env = {3:status,"step_read_13":mark}
    if tag==15:
        # Positive mark and freshness are checked separately in takeover().
        body = lines[930:934]+[lines[954]]+lines[1627:1643]
        p = fragment(body,{**env,163:qty,213:closed,219:opened,223:room})
        return compare(project,"offer_call_atmark",1,{},dict(status=status),domain,p.ok,
                       "Offer 15 at-mark execution")
    else:
        shift = 29 if tag==23 else 0
        body = chunk(lines,4,4)+chunk(lines,15,10)+chunk(lines,58+shift,54)
        p = fragment(body,{**env,(64 if tag==23 else 36):price,47+shift:closed,53+shift:opened,
                     57+shift:room,("quote_size" if tag==23 else "leg_qty"):qty})
        prove(f"Offer {tag} movement flags",domain,z.And(*p.flags))
    return compare(project,"offer_call_price",2,dict(quantity=qty,closed=closed,opened=opened,
        price=price,allowance=room),dict(mark=mark,status=status),domain,p.ok,f"Offer {tag} price band")


def limits(project,tag,lines):
    delta = {11:0,15:159,23:29}[tag]
    zero = {11:69,15:228,23:98}[tag]
    x,y,l,r,cap,value,opened = z.Ints("basis_l basis_s oi_l oi_s cap notional opened")
    at = lines.index(f"var calc{258+delta}:u64 = 0")
    body = [f"require calc{n+delta} <= 10000000000000000 else 114" for n in (235,255)]
    for statement in body:
        require(lines.count(statement)==1, "side basis cap")
    inputs = {235+delta:x,255+delta:y,233+delta:l,253+delta:r,
              260+delta:value,"step_read_19":cap,{11:53,15:219,23:82}[tag]:opened}
    p = fragment(body+chunk(lines,zero,4)+lines[at:at+6]+lines[at+9:at+25],inputs)
    domain = words(*inputs.values())
    prove(f"Offer {tag} open interest flags",domain,z.And(*p.flags))
    return compare(project,"offer_call_limits",2,dict(opened=opened,notional=value,maximum=cap),
        dict(left_units=x,right_units=y,oi_long=l,oi_short=r),domain,p.ok,
        f"Offer {tag} raw and open-interest caps")


def funds(project,tag,lines,i):
    cash,d,f,g,p = z.Ints("cash debt released received paid")
    if tag==15:
        start = (3301,3346)[i]
        base = 686+16*i
        inputs = {base:d,base+1:f,base+2:g,base+3:p,("st_capL" if not i else "st_capT"):cash}
        output = base+9
    else:
        side = "TM"[i]
        start = lines.index(f"require input_cap{side} >= st_d{side} else 107")
        inputs = {"input_cap"+side:cash,**{"st_"+s+side:v for s,v in zip("dfgp",(d,f,g,p),strict=True)}}
        output = 4+4*i
    q = fragment([s.replace("finishcalc","calc") for s in lines[start:start+8]],inputs)
    return compare(project,"offer_call_funds",1,
        dict(debt=d,released=f,received=g,paid=p),dict(cash=cash),words(*inputs.values()),
        q.ok,f"Offer {tag} balance settlement {i}",dict(cash=q[output]))


def margins(project,tag,lines,i):
    suffix = [s.replace("finishcalc","calc") for s in lines[lines.index(
        "require input_capT >= st_dT else 107"):]]
    capital,locked,mm,im,counts,credit,g,p = z.Ints("capital locked mm im counts credit got payment")
    inputs = {"finishstate4":counts,"finishstate"+str(1+5*i):capital,
              "finishstate"+str(2+5*i):g,"finishstate"+str(3+5*i):p,
              "finishstate"+str(10+i):credit}
    for j,v in enumerate((locked,mm,im)):
        inputs[f"finish{i}sum{j}"] = v
    start = suffix.index("let calc41:u64 = finishstate4 % 65536")
    mid = suffix.index("let calc63:u64 = finishstate4 / 65536")
    stop = suffix.index("bid.cash = finishstate1")
    q = fragment(suffix[start:mid] if i==0 else suffix[mid:stop],inputs)
    needed = (counts/(2**(16*i)))%65536!=0
    return compare(project,"trade_margin",1,
        dict(needs_initial=z.If(needed,1,0),stale=(counts/(2**(32+i)))%2,
             received=g,paid=p,credit=credit),dict(capital=capital,locked=locked,mm=mm,im=im),
        words(*inputs.values()),q.ok,f"Offer {tag} final margins {i}")


def takeover(project,lines):
    a,b = z.Ints("first_gain second_gain")
    clean = fragment([s.replace("fn2_calc","calc") for s in lines[648:653]],{122:a,131:b})
    result = [compare(project,"offer_call_unpaid",2,{},dict(left_gain=a,right_gain=b),
                      words(a,b),clean.ok,"Offer 15 unpaid balances")]

    status,packed,mark,last,slot,age = z.Ints("status packed mark last slot age")
    tl,ts,ll,ls = z.Ints("taker_long taker_short loser_long loser_short")
    env = {3:status,"st_flags":packed,"step_read_13":mark,"step_read_25":last,
           "step_read_26":age,"st_slot":slot,"step_fn0_calc5":tl,"step_fn0_calc8":ts,
           "step_fn1_calc5":ll,"step_fn1_calc8":ls}
    p = fragment(lines[930:934]+lines[954:984]+lines[1046:1074],env)
    domain = z.And(words(*env.values()),bits(status))
    prove("Offer 15 stale and direction flag products",domain,z.And(*p.flags))
    result.append(compare(project,"offer_call_taker",3,dict(slot_now=slot,last_slot=last,
        staleness=age,stale=(packed/2**32)%2,status=status,mark=mark),
        dict(taker_long=tl,taker_short=ts,loser_long=ll,loser_short=ls),
        domain,p.ok,"Offer 15 live market and compatible sides"))

    cash,locked,row,mm,rowmm,gains,gain = z.Ints("cash locked row_lock mm row_mm all_gains gain")
    env = dict(st_capL=cash,st_lockL=locked,step_read_41=row,step_read_39=rowmm,
               st_mmL=mm,st_gains=gains,step_read_38=gain)
    q = fragment(lines[984:1046],env)
    domain = words(*env.values())
    prove("Offer 15 liquidation flag products",domain,z.And(*q.flags))
    result.append(compare(project,"offer_call_trigger",1,dict(total_gain=gains,row_gain=gain,
        threshold=rowmm*3/5),dict(capital=cash,locked=locked,row_lock=row,maintenance=mm,row_mm=rowmm),
        domain,q.ok,"Offer 15 liquidation trigger"))

    asked,held,small,enough = z.Ints("asked held small enough")
    q = fragment([lines[1110],*lines[1369:1421],lines[1567]],
                 {"leg_value":asked,59:held,126:small,154:enough})
    domain = words(asked,held,small,enough)
    prove("Offer 15 minimum piece flags",domain,z.And(*q.flags))
    result.append(compare(project,"offer_call_piece",3,dict(asked=asked,held=held,smallest=small,
        enough=enough),dict(needed=ZERO,quantity=ZERO),domain,q.ok,"Offer 15 quantity and partial close",
        dict(needed=q[161],quantity=q[163])))

    target,credit,im = z.Ints("target credit im")
    env = {721:cash,722:locked,699:target,701:im,750:credit}
    q = fragment(lines[3501:3517],env)
    result.append(compare(project,"offer_call_credit",2,dict(target=target,credit=credit),
        dict(capital=cash,locked=locked,initial=im),words(*env.values()),q.ok,
        "Offer 15 target lock and credit"))

    size = z.Int("size")
    q = fragment([s.replace("finishcalc","calc") for s in lines[3727:3739]],
                 dict(finishstate11=packed,input_len=size))
    result.append(compare(project,"offer_call_length",2,dict(byte_count=size),
        dict(requests=packed%65536,markets=(packed/65536)%65536),words(size,packed),q.ok,
        "Offer 15 single request and exact length"))
    return result


def capacity(project,tag,lines):
    # Once market order and first-hit keys are established, a nonzero
    # request either reuses that unique hit or consumes the first free row.
    # The latter remains occupied until finish. Pad absent group entries
    # with zeros. A prefix with no remaining slot is a modeled refusal.
    x,y = z.Ints("used_left used_right")
    initial = (x,y)
    hits = [z.IntVector("hit"+str(j),16) for j in range(2)]
    requests = z.IntVector("requested",16)
    added = [z.IntVector("added"+str(j),16) for j in range(2)]
    domain = [words(x,y),x<=8,y<=8]
    # At any still-live prefix 'if increment then count < 8'
    # is equivalent to bounding the updated count. This replaces each
    # branch locally without restricting the complete vector of requests.
    prefix,inc = z.Ints("prefix inc")
    prove(f"Offer {tag} prefix capacity transition",
          z.And(0<=prefix,prefix<=8,0<=inc,inc<=1),
          z.Implies(inc==1,prefix<8)==(prefix+inc<=8))
    conditions = []
    for i,request in enumerate(requests):
        domain.extend([0<=request,request<=1])
        conditions.append(z.Sum(requests[:i+1])<=8)
        for j in range(2):
            hit,add = hits[j][i],added[j][i]
            domain.extend([0<=hit,hit<=1,0<=add,add<=request,add<=1-hit,add>=request-hit])
            used = initial[j]+(z.Sum(added[j][:i]) if i else 0)
            conditions.append(used+add<=8)
    l,r = (z.Sum(xs) for xs in hits)
    a,b = (z.Sum(xs) for xs in added)
    valid = z.And(l==x,r==y,*conditions)
    summary = compare(project,"offer_call_capacity",4,
        dict(offered=z.Sum(requests),new_left=a,new_right=b,covered_left=l,covered_right=r),
        dict(left_used=x,right_used=y),z.And(*domain),valid,
        f"Offer {tag} all sixteen request and placement prefixes",dict(left_used=x+a,right_used=y+b))
    digit = z.Int("digit")
    start = lines.index("if finish0index1 != 0")
    p = fragment(lines[start:start+2]+["end"],dict(finish0index1=digit))
    return [summary,compare(project,"offer_call_digit",1,{},dict(digit=digit),
                  z.And(0<=digit,digit<16),p.ok,f"Offer {tag} touched row decoding")]


def audit_sites(tag,lines,arithmetic_sites):
    # Explicit require sites at the pinned source coordinates, separate
    # from implicit checked operations and from the loader. Ensure that
    # every such guard has an assigned stage, including nested branches.
    groups = {
        11: dict(entry=range(9,20),market=(53,54,55,721),scan=(68,77,742,754),
                 selection=(767,778,786,788,789,791,793,794),coverage=(725,726),
                 settled=(433,434,435,436,438,597,598,599,600,602),order=(904,942,952,979),
                 band=(903,1086,1092),limits=(1675,1745,1770),funds=(2914,2920,2922,2928),
                 touched=(2947,3009),margin=(3121,3127,3149,3174,3180,3202)),
        15: dict(entry=range(8,18),market=(57,58,59,785),scan=(69,78,803,815),
                 selection=(828,839,847,849,850,852,854,855),coverage=(789,790),
                 settled=(353,354,355,356,358,517,518,519,520,522),unpaid=(652,),
                 live=(954,983,1073),trigger=(1045,),quantity=(1110,1420,1567),band=(1636,1642),
                 limits=(2225,2295,2320),funds=(3301,3307,3346,3352),credit=(3503,3516),
                 touched=(3642,3671),length=(3728,3738)),
        23: dict(entry=range(11,26),market=(111,112,113,896),scan=(126,135,993,1005),
                 selection=(1018,1029,1037,1039,1040,1042,1044,1045),coverage=(964,965),
                 settled=(410,411,412,413,415,655,656,657,658,660),request=(779,),
                 response=(969,970,971,979,3459),quote=(1202,1212,1243,1253,1374),
                 band=(1154,1481,1487),limits=(2070,2140,2165),
                 funds=(3460,3466,3468,3474),touched=(3493,3555),
                 margin=(3667,3673,3695,3720,3726,3748))
    }[tag]
    sites = {key:[i+1 for i in ids] for key,ids in groups.items()}
    for name,indices in zip(("add","subtract","divisor","narrow"),arithmetic_sites.values(),strict=True):
        sites[name] = indices
    actual = [i+1 for i,line in enumerate(lines) if line.startswith("require ")]
    require(sorted(i for ids in sites.values() for i in ids)==actual,
            "unclassified or repeated explicit guard "+str(tag))
    return sites


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER,"offer admission build")
    execution.control_laws()
    cases,contracts = {},[]
    for tag in (11,15,23):
        key = str(tag)
        row = inventory[key]
        data = (project/row["output"]).read_bytes()
        digest = sha256(data).hexdigest()
        frame = history["selectors"][key]
        require(row["generated"] and digest==PINS[tag][1]==row["source_sha256"]==
                build["bindings"][key]["source"]==frame["source_sha256"] and
                frame["external_calls"]==int(tag==23),"offer admission binding "+key)
        source = data.decode("ascii")
        shape(tag,source)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        execution.begin()
        checks = [entry(project,tag,lines)]
        checks.extend(traversal(project,tag,lines))
        checks.extend(capacity(project,tag,lines))
        amounts,sites = arithmetic(project,tag,lines)
        guards = audit_sites(tag,lines,sites)
        checks.extend(amounts)
        checks.extend(settled(project,tag,lines))
        checks.extend(conversions(project,tag,lines))
        if tag==11:
            checks.append(direct(project,lines))
        elif tag==23:
            checks.extend(matcher(project,lines))
        else:
            checks.extend(takeover(project,lines))
        checks.extend((movement(project,tag,lines),limits(project,tag,lines)))
        for i in range(2):
            checks.append(funds(project,tag,lines,i))
            if tag!=15:
                checks.append(margins(project,tag,lines,i))
        checks.extend(execution.atoms(project,compare))
        linkage = execution.Link(source,tag,checks,guards).run()
        require(all(c["admission_checked"] for c in checks),"missing guard comparison")
        cases[key] = dict(source_sha256=digest,contracts=checks,explicit_guards=guards,
                          composition=linkage,composed_source_guards=True,whole_call_admission=False)
        contracts.extend(checks)
    return dict(target="OfferCall traversal and callback admission",scope=__doc__,
                contracts=contracts,selectors=cases,formal_equivalence=False,
                traversal_lemmas=lemmas(),composed_source_guards=True,whole_call_admission=False)
