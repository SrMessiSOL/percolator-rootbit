"""Per-fill connection of physical portfolio words to the side arithmetic.

The held, issued and taken quantities use the conversion lemmas of
current_market_limits. Use the successful, distinct visits, Sane and
Counted input, byte frames and zero-only wipes of the companion proofs.
This checks which account receives each side, not just the sum over the
pair. The change in the *contract value* of those units is separate.
"""
from hashlib import sha256

import z3 as z
from rb.bounded_paths import read_bytes

from backing_invariants import least, prove, require, words
from current_count_trade import finish
from current_market_limits import FILL
from current_offer_index import OUT, ROT
from current_offer_state import Edges, roles, same
from current_trading import block, chunk
from source_offer import PINS, shape


def trace(tag,t):
    e = Edges(tag,t)
    d = FILL[tag][1]
    first = {11:403,15:542,23:432}[tag]
    for j in range(16):
        row = (j,)
        gate = e.one("let","step_tail_0",row).path

        def arithmetic(num,op,prefix="step_fn2_calc"):
            # The first assignment is the non-wrapping arm. Check the
            # emitted arm selection and absence of wrap in paired().
            a,b = e.get("set",prefix+str(num),row)
            require(z.is_app_of(a.value,op),"unit expression "+str(num))
            return a.value.children()

        for i,role in enumerate(roles(tag)):
            stores = e.writes[role][12*j:12*j+12]
            base = e.one("let","step_row_"+str(i),row).value
            tail = e.one("let","step_tail_"+str(i),row).value
            same(base,z.IntVal(136)+tail,"unit read and write address")
            pack = f"step_fn{4+i}_calc"
            for index,offset in enumerate((0,48)):
                n = (28 if tag==15 else 25)+7*i+index
                before = e.one("let","step_read_"+str(n),row)
                same(before.path,gate,"unit input gate")
                same(before.value,read_bytes(stores[4].after,base+offset-136,8),
                     "unit and side from selected slot")
                event = stores[5+index]
                same(event.path,gate,"unit output gate")
                require(z.eq(event.offset,tail+offset) or (offset==0 and z.eq(event.offset,tail)),
                        "unit and side back to selected slot")
                e.local(row,5+index,event.value,gate,pack)
            pair = arithmetic(6,z.Z3_OP_ADD,pack)
            for num,value in zip(OUT[tag][i][:2],pair,strict=True):
                e.local(row,num,value,gate)
        for side in range(2):
            # The market and the two rows really consume the very same
            # issue/retire terms. In particular these are not fresh
            # arbitrary quantities with matching numerical bounds.
            n = d+20*side
            buy,sell = first+side,first+5+side
            add,cut = (sell,buy) if side else (buy,sell)
            opening,issued = arithmetic(add,z.Z3_OP_ADD)
            closing,taken = arithmetic(cut,z.Z3_OP_SUB)
            for owner,old in ((side,opening),(1-side,closing)):
                decoder = 8 if side else 5
                if tag==11:
                    e.local(row,decoder,old,gate,f"step_fn{owner}_calc")
                else:
                    reg = ROT[tag]+1+7*owner+side
                    e.local(row,reg,old,gate)
                    left,right = e.get("set","step_fn2_calc"+str(reg),row)
                    for who,arm in ((owner,left),(1-owner,right)):
                        e.local(row,decoder,arm.value,gate,f"step_fn{who}_calc")
            e.local(row,227+n,issued,gate)
            e.local(row,231+n,taken,gate)
            market = f"market[{j}]"
            suffix = "Short" if side else "Long"
            for lane,field in enumerate(("oi","rawBasis")):
                key = market+"."+field+suffix
                at = 320+16*lane+8*side
                require(t.layout[market][field+suffix]==(at,"u64"),"market units layout")
                initial = e.one("let","step_read_"+str(1+3*side+lane),row)
                same(initial.value,t.initial[key],"initial side quantity")
                same(initial.path,gate,"quantity read gate")
                post = e.one("set",key,row)
                same(post.path,gate,"market quantity gate")
                e.local(row,233+n+2*lane,post.value,gate)
                require(z.is_add(post.value),"market update addition")
                remainder,plus = post.value.children()
                e.local(row,232+n+2*lane,remainder,gate)
                old,minus = arithmetic(232+n+2*lane,z.Z3_OP_SUB)
                same(initial.value,old,"subtract from same side")
                if lane:
                    same(issued,plus,"issue counted in both records")
                    same(taken,minus,"retirement counted in both records")
                else:
                    e.local(row,220+n,plus,gate)
                    e.local(row,217+n+side,minus,gate)
                e.merged(initial.value,[(gate,post.value)],t.env[key],"market units final")
    return e.cut_count


def split(tag,lines):
    shift,d,hl,hs,_,_,qty = FILL[tag]
    q,long,short = z.Ints("fill_qty held_long held_short")
    p = block(chunk(lines,44+shift,50)+chunk(lines,215+d,32)+chunk(lines,237+d,24),
              {qty:q,hl:long,hs:short})
    l,s = least(q,long),least(q,short)
    prove("Units exact retire and issue "+str(tag),words(q,long,short),z.And(p.ok,
          p[217+d]==l,p[238+d]==s,p[220+d]==q-s,p[240+d]==q-l,
          z.Implies(p[220+d]>0,p[238+d]==short),
          z.Implies(p[240+d]>0,p[217+d]==long)))


def paired(tag,lines):
    # Same physical ordering as the decoded rows of current_offer_index.
    # Buyer and seller can exchange places going in *and* coming out.
    _,d,_,_,sl_key,bs_key,_ = FILL[tag]
    first = {11:403,15:542,23:432}[tag]
    a,b,c,h = z.Ints("long0 short0 long1 short1")
    il,tl,is_,ts = z.Ints("issued_long taken_long issued_short taken_short")
    ml,ms,buys = z.Ints("market_long market_short buys")
    env = {"step_fn0_calc5":a,"step_fn0_calc8":b,"step_fn1_calc5":c,"step_fn1_calc8":h,
           227+d:il,231+d:tl,247+d:is_,251+d:ts,"step_read_2":ml,"step_read_5":ms}
    code = []
    direct = z.BoolVal(True)
    if tag==23:
        env["leg_buys"] = buys
        direct = buys!=0
        code += chunk(lines,18,4)+chunk(lines,47,10)
    elif tag==15:
        direct = c!=0
        code += chunk(lines,52,4)+chunk(lines,185,10)
    if tag!=11:
        code += chunk(lines,ROT[tag]+1,12)+chunk(lines,ROT[tag]+8,12)
    code += chunk(lines,234+d,8)+chunk(lines,254+d,8)
    code += chunk(lines,first,12)+chunk(lines,first+5,12)
    for i,role in enumerate(roles(tag)):
        if tag!=11:
            code += chunk(lines,OUT[tag][i][0],12)
        pack = f"step_fn{i+4}_calc"
        at = lines.index(f"var {pack}2:u64 = 0")
        code.extend(s.replace(pack,f"calc{4+i}00") for s in lines[at:at+24])
        finish(tag,lines,i,role)
    f = block(code,env)
    def value(k):
        return env[k] if isinstance(k,str) else f[k]

    base = z.And(words(*env.values()),z.Or(a==0,b==0),z.Or(c==0,h==0),
                 a+c<=ml,b+h<=ms)
    for straight in ((True,) if tag==11 else (True,False)):
        bl,bs,sl,ss = (a,b,c,h) if straight else (c,h,a,b)
        # The conversion bounds give taken <= old. An issue requires
        # closing every contract on the opposite side (split), at which
        # point even its final fractional residue is retired.
        ok = z.And(base,direct==straight,tl<=sl,ts<=bs,
                   z.Or(il==0,ts==bs),z.Or(is_==0,tl==sl),f.ok)
        buyer,seller = (bl+il,bs-ts),(sl-tl,ss+is_)
        physical = (buyer,seller) if straight else (seller,buyer)
        result = [value(sl_key)==sl,value(bs_key)==bs,f[235+d]==ml-tl+il,
                  f[255+d]==ms-ts+is_,f[235+d]-buyer[0]-seller[0]==ml-a-c,
                  f[255+d]-buyer[1]-seller[1]==ms-b-h]
        for i,(long,short) in enumerate(physical):
            offset = (4+i)*1000
            side = f[offset+5]/256%256
            raw = f[offset+6]
            result.extend((f[offset+5]%256==1,raw==long+short,
                           z.If(side==1,raw,0)==long,z.If(side==2,raw,0)==short))
        prove("Units per physical row "+str((tag,straight)),ok,z.And(*result))


def verify(tag,t,source):
    require(tag in FILL and t.group_size==16 and sha256(source.encode()).hexdigest()==PINS[tag][1],
            "unit source binding")
    shape(tag,source)
    lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
    merges = trace(tag,t)
    split(tag,lines)
    paired(tag,lines)
    targets = (["TakeoverText.OthersKeepTheirs"] if tag==15 else
               ["TradeText.PositionsMove","TradeText.OthersKeepTheirs"])
    return dict(targets=targets,scope=__doc__,rows=16,unit_stores=32,market_stores=64,
                merges=merges,formal_equivalence=False,history_proved=False)
