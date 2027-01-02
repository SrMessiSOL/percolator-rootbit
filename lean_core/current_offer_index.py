"""NoRugText.LockStays on the surviving OfferCall slot, selectors 11, 15, 23.

Use the same typed trace as current_offer_state. At each enabled fill
the market indices, selected row loads, +56 store, paid gain, final
margin and lock are bound to the emitted registers. Replay their scalar
definitions for arbitrary values. Derive the loss of the original side,
including the case where bookedBy sees an unchanged entryK.

Use incoming Sane and the successful, distinct ordered visits and checked
memory semantics of the linked row proofs. The conclusion concerns the
NotSmaller step of Tallied over these records. Empty or cleared rows and
side changes cannot witness that premise.
"""
from hashlib import sha256

import z3 as z
from rb.bounded_paths import read_bytes
from backing_invariants import MAX, least, prove, require, words
from current_backed import sub
from current_offer_state import Edges, roles, same
from current_trading import block, chunk
from source_offer import PINS, shape

Z = z.IntVal(0)
SCALE = 10**10
# Offset in bookBoth, offset in place, rotation, oriented input and
# final long/short, entryK, unpaid, maintenance and lock registers.
BOOK = {11:0,15:159,23:29}
PLACE = {11:0,15:135,23:29}
ROT = {15:186,23:48}
OUT = {11:((403,404,422,213,443,457),(408,409,462,214,483,497)),
       15:((648,649,650,651,652,723),(664,665,666,667,668,717)),
       23:((542,543,544,545,546,548),(558,559,560,561,562,564))}


def wire(tag,t,lines):
    e = Edges(tag,t)
    # The five stores before the loads touch only the market ID and
    # key. current_sane_link proves non-reuse and the sibling frame.
    for j in range(16):
        row = (j,)
        gate = e.one("let","step_tail_0",row).path
        for n,name,off in ((0,"kLong",304),(3,"kShort",312)):
            market = "market["+str(j)+"]"
            require(t.layout[market][name]==(off,"u64"),"index layout")
            loaded = e.one("let","step_read_"+str(n),row)
            same(loaded.path,gate,"index read enabled")
            same(loaded.value,t.initial[market+"."+name],"initial side index")
            same(loaded.value,t.env[market+"."+name],"unchanged side index")
        for i,role in enumerate(roles(tag)):
            chunk0 = e.writes[role][12*j:12*j+12]
            tail = e.one("let","step_tail_"+str(i),row).value
            base = e.one("let","step_row_"+str(i),row).value
            same(base,z.IntVal(136)+tail,"index position address")
            first = (28 if tag==15 else 25)+7*i
            for n,off in enumerate((0,48,56,64,72,80,88)):
                load = e.one("let","step_read_"+str(first+n),row)
                same(load.path,gate,"position read gate")
                same(load.value,read_bytes(chunk0[4].after,base+off-136,8),"same pre-fill row")
            for index,off,num in zip((7,8,9,11),(56,64,72,88),OUT[tag][i][2:],strict=True):
                store = chunk0[index]
                same(store.path,gate,"entryK, gain, margin and lock gate")
                same(store.offset,tail+off,"same post-fill row")
                e.local(row,num,store.value,gate)
                request = f"store64(tail({role}), step_tail_{i} + {off}, calc{num})"
                require(lines.count(request)==1,"index or cash store "+request)
            # An enabled trade top-up can only replace the word at
            # +88. In either finish the other write to +56 is a wipe.
            stride = 12+int(tag!=15)
            for k in (range(8) if j==0 else ()):
                start = 16*12+stride*k
                pos = e.one("let",f"finish{i}pos",(k,)).value
                if tag!=15:
                    same(e.writes[role][start].offset,pos+88,"top-up avoids entryK")
                wipe = e.writes[role][start+stride-12:start+stride]
                same(wipe[7].offset,pos+z.IntVal(7)*8,"wipe index")
                same(wipe[7].path,wipe[0].path,"entryK removed only with active byte")
                same(wipe[7].value,Z,"cleared entryK")
    return e.cut_count


def inputs(tag,lines):
    # Decode arbitrary side bytes, including both sides of each physical
    # portfolio. The two orientations permute all relevant words together.
    head,raw,entry,gain,lock = (z.IntVector(n,2) for n in
                                ("head","basis","entry","prior","lock"))
    K,J = z.Ints("long_index short_index")
    flag = z.Int("orientation")
    fee_lock = z.Int("loser_after_fee")
    d = BOOK[tag]
    fields,values,code = {},[],[]
    for i in range(2):
        first = (28 if tag==15 else 25)+7*i
        def rd(n):
            return "step_read_"+str(first+n)
        fields.update({rd(0):head[i],rd(1):raw[i],rd(2):entry[i],rd(3):gain[i],rd(6):lock[i]})
        fn = f"step_fn{i}_calc"
        at = lines.index(f"let {fn}1:u64 = {rd(0)} / 256")
        decoder = block([s.replace(fn,"calc") for s in lines[at:at+14]],
                        {rd(0):head[i],rd(1):raw[i]})
        side = head[i]/256%256
        sane = z.And(words(head[i],raw[i]),side<=2,(side==0)==(raw[i]==0))
        prove("Index side decoder "+str(i),sane,z.And(decoder.ok,
              decoder[5]==z.If(side==1,raw[i],0),decoder[8]==z.If(side==2,raw[i],0)))
        fields[fn+"5"],fields[fn+"8"] = decoder[5],decoder[8]
        values.append((rd(2),rd(3),rd(6)))
    if tag!=11:
        switch = ROT[tag]
        fields[switch] = flag
        if tag==15:
            fields[184] = fee_lock
        for i in range(2):
            start = switch+1+7*i
            code.extend(chunk(lines,start,24)+chunk(lines,start+6,6))
            values[i] = start+2,start+3,start+6
    fields.update(step_read_0=K,step_read_3=J)
    # The booking select and the sum of raw units use the same order.
    p = block(code+chunk(lines,73+d,24),fields)
    domain = z.And(words(*fields.values(),flag),flag<=1,
          *(z.And(h/256%256<=2,(h/256%256==0)==(u==0)) for h,u in zip(head,raw,strict=True)))
    def val(k):
        return p[k] if isinstance(k,int) else fields[k]
    for direction in ((1,) if tag==11 else (0,1)):
        for i in range(2):
            n = i if direction else 1-i
            side = head[i]/256%256
            ent,g,l = (val(k) for k in values[n])
            incoming = fee_lock if tag==15 and i==1 else lock[i]
            prove("Index booking role "+str((tag,i,direction)),z.And(domain,flag==direction),
                  z.And(p.ok,p[73+d+2*n]==z.If(side==1,K,J),p[76+d+n]==raw[i],
                        ent==entry[i],g==gain[i],l==incoming))
    return values


def loss(tag,lines,i,operands):
    # Current and previous entryK are the actual values wired by inputs.
    # Check the operands of all five wide products before factoring the
    # products out of the linear parts of the proof.
    d = BOOK[tag]
    b = d+52*i
    idx,qty = 73+d+2*i,76+d+i
    ent,gain,lock = operands
    current,old,raw,up,down = z.Ints("current old raw rise_product fall_product")
    section = chunk(lines,80+b,67)
    require(section[-1]=="end","booking delta boundary")
    for n,name,count in ((80,"pos_product",2),(88,"neg_product",3)):
        term = f"u128(calc{qty}) * u128(calc{n+b})"
        require(sum(s.count(term) for s in section)==count,"price delta product")
        section = [s.replace(term,f"u128({name})") for s in section]
    f = block(section,{idx:current,ent:old,"pos_product":up,"neg_product":down})
    base = z.And(words(current,old,raw),up>=0,down>=0,up<=MAX**2,down<=MAX**2)
    prove("Index sign and raw product operands "+str(i),base,z.And(
        f[80+b]==sub(current,old),f[88+b]==sub(old,current)))
    # The positive and negative arguments have opposite support.
    # Establish this universally for exact source multiplication.
    u,h,k = z.Reals("quantity positive_delta negative_delta")
    prove("Index signed product fit "+str(i),
          z.And(0<=u,u<=MAX,0<=h,h<=MAX,0<=k,k<=MAX,z.Or(h==0,k==0)),
          z.And(u*h<=MAX**2,u*k<=MAX**2,u*h-u*k==u*(h-k),
                z.Or(u*h==0,u*k==0),z.Implies(h==k,z.And(u*h==0,u*k==0))),"QF_NRA")
    # A negative signed move rounds down, including any remainder.
    # Check both branches of the high-word saturation guard.
    win,fall = f[85+b],f[101+b]
    prove("Index rise and fall "+str(i),base,z.And(f.ok,
          win==least(up/SCALE,MAX),fall==least((down+SCALE-1)/SCALE,MAX)))
    win,fall = least(up/SCALE,MAX),least((down+SCALE-1)/SCALE,MAX)
    rate = (up-down)/SCALE
    sign = z.And(base,z.Or(up==0,down==0),
                 z.Implies(old==current,z.And(up==0,down==0)))
    prove("Index rounded and saturated result "+str(i),sign,z.And(
        win==least(sub(rate,0),MAX),fall==least(sub(0,rate),MAX),
        z.Implies(old==current,z.And(win==0,fall==0))))
    # Booking the second row uses the new total. Audit.booked uses the
    # initial total. The positive caps may differ. Neither changes loss.
    total,earlier,prior,held,move = z.Ints("total first_total prior held signed_move")
    won,lost = least(sub(move,0),MAX),least(sub(0,move),MAX)
    first = "step_read_8" if i==0 else 114+d
    env = {first:total,gain:prior,lock:held,85+b:won,101+b:lost}
    p = block(chunk(lines,103+b,50)+chunk(lines,121+b,18),env)
    bound = z.And(words(total,earlier,prior,held),prior<=total,prior<=earlier)
    booked = prior+least(won,MAX-earlier)-lost
    deficit = sub(0,booked)
    prove("Index net lock loss at original total "+str(i),bound,z.And(
          p.ok,p[110+b]==deficit,p[121+b]==sub(held,deficit),
          p[122+b]==sub(prior+least(won,MAX-total),lost),
          z.Implies(deficit>0,p[122+b]==0),z.Implies(move==0,deficit==0)))


def payment(tag,lines,values):
    # An arbitrary successful payment, including zero. Do not impose
    # extra room in the vault. The actual checked adds guard the cash.
    d = BOOK[tag]
    claim0,claim1,x,y,owed,available,active,pool,cross,lent = z.Ints(
          "gain0 gain1 lock0 lock1 owed available active pool cross lent")
    start = lines.index(f"require calc{122+d} <= {MAX} - calc{174+d} else 34")
    env = {122+d:claim0,174+d:claim1,121+d:x,173+d:y,166+d:owed,
           194+d:available,4:active,180+d:pool,178+d:cross,181+d:lent}
    p = block(lines[start:start+2]+chunk(lines,195+d,80),env)
    # Check the enable bit on the actual packed market word.
    status,pad,front,marker = z.Ints("status padding front marker")
    word = marker+2**32*status+2**40*pad+2**48*front
    require("let step_read_17:u64 = u64(market.marker) + u64(market.status) * 4294967296 + "
            "u64(market.pad) * 1099511627776 + u64(market.maxFrontBps) * 281474976710656" in lines,
            "payment status word")
    base = z.And(words(status,pad,front,marker),status<256,pad<256,front<65536,marker<2**32)
    at = lines.index("let calc1:u64 = step_read_17 / 281474976710656")
    code = lines[at:at+7]
    require(code[1:3]==["let calc2:u64 = step_read_17 / 4294967296",
                        "let calc3:u64 = calc2 % 256"],"status slice")
    high = status+256*pad+65536*front
    upper = pad+256*front
    # Unique quotient and remainder at each of the two divisions.
    # Separate the packed lanes from the decision on any decoded byte.
    prove("Index status Euclidean decomposition",base,z.And(
          words(word,high,upper),word==high*2**32+marker,0<=marker,marker<2**32,
          high==upper*256+status,0<=status,status<256))
    raw = z.Int("status_word")
    hdr = block(code,{"step_read_17":raw})
    prove("Index paid status guard",words(raw),z.And(hdr.ok,hdr[4]==z.If(hdr[3]==0,1,0)))
    ok = z.And(words(*env.values()),active<=1,p.ok)
    both = z.And(active==1,owed<=available)
    paid = (z.If(both,claim0,0),z.If(both,claim1,0))
    equalities = []
    for i,(claim,left) in enumerate(((claim0,x),(claim1,y))):
        equalities.extend([p[209+d+i]==paid[i],p[211+d+i]==left+paid[i],
                           p[213+d+i]==claim-paid[i],paid[i]<=claim])
    prove("Index paid exactly on active and funded",ok,z.And(*equalities))
    for i,(_,_,lock) in enumerate(values):
        q = PLACE[tag]+40*i
        held,margin,cash = z.Ints("locked margin cash")
        clip = block(chunk(lines,455+q,18),{lock:held,211+d+i:cash,443+q:margin})
        prove("Index retained after receipt "+str(i),words(held,margin,cash),
              z.And(clip.ok,clip[457+q]==least(least(held,cash),margin)))


def outputs(tag,lines):
    # Execute the emitted two side choices and any reverse permutation,
    # then the actual packer of each physical record.
    shift = PLACE[tag]
    raw = {11:403,15:542,23:432}[tag]
    K,J,flag = z.Ints("K_long K_short orientation")
    env = {"step_read_0":K,"step_read_3":J}
    code = []
    sides = []
    for i in range(2):
        long,short,unpaid,mm,lock = z.Ints(" ".join(n+str(i) for n in
                                            ("long","short","unpaid","mm","lock")))
        sides.append((long,short,unpaid,mm,lock))
        b = shift+40*i
        env.update({raw+5*i:long,raw+5*i+1:short,213+BOOK[tag]+i:unpaid,
                    443+b:mm,457+b:lock})
        code += chunk(lines,420+b,16)
    if tag!=11:
        env[ROT[tag]] = flag
        for i in range(2):
            head = OUT[tag][i][0]
            code += chunk(lines,head,30)+chunk(lines,head+6,6)
    p = block(code,env)
    dom = z.And(words(*env.values(),flag),flag<=1,*(z.Or(a==0,b==0) for a,b,*_ in sides))
    def value(n):
        return env[n] if n in env else p[n]
    for i,role in enumerate(roles(tag)):
        l,s,index,unpaid,mm,lock = OUT[tag][i]
        clip = 654+16*i if tag==15 else lock
        pack = f"step_fn{4+i}_calc"
        start = lines.index(f"var {pack}2:u64 = 0")
        q = block([x.replace(pack,"calc") for x in lines[start:start+24]],{l:value(l),s:value(s)})
        for direction in ((1,) if tag==11 else (0,1)):
            a,b,u,m,h = sides[i if direction else 1-i]
            side = z.If(a!=0,1,z.If(b!=0,2,0))
            prove("Index posted side and entryK "+str((tag,role,direction)),
                  z.And(dom,flag==direction),z.And(p.ok,q.ok,
                  q[5]==1+256*side,q[6]==a+b,value(unpaid)==u,value(mm)==m,value(clip)==h,
                  value(index)==z.If(side==1,K,z.If(side==2,J,0))))



def finish(tag,lines):
    from current_count_trade import finish as check_wipe
    cash,lock,mm,raw,gain = z.Ints("free locked mm raw gain")
    for i,role in enumerate(roles(tag)):
        check_wipe(tag,lines,i,role)
        if tag==15:
            if i==0:
                f = block(lines[3384:3402]+lines[3408:3414],{652:mm,654:lock,711:cash})
                prove("Index taker final lock",z.And(words(lock,cash,mm),lock<=mm),
                      z.And(f.ok,f[723]>=lock))
            continue
        n = 9+16*i
        at = lines.index(f"let finishcalc{n}:u64 = load64({role}, 224 + finish{i}pos)")
        require(lines[at+1]==f"let finishcalc{n+1}:u64 = load64({role}, 208 + finish{i}pos)",
                "retained margin")
        f = block([s.replace("finishcalc","calc") for s in lines[at+4:at+48]],
                  {"finishstate"+str(1+5*i):cash,n:lock,n+1:mm,n+2:raw,n+3:gain})
        prove("Index live finish "+role,z.And(words(cash,lock,mm,raw,gain),lock<=mm,raw>0),
              z.And(f.ok,*f.flags,f[n+9]>=lock,f[n+14]==0))


def loser(lines):
    from current_growth import allocation
    allocation(lines)
    minimum,ask,held,wanted = z.Ints("minimum ask held wanted")
    q = block(lines[1369:1399],{126:minimum,154:ask,59:held,"leg_value":wanted})
    require("require 0 < calc163 else 103" in lines,"takeover positive piece")
    prove("Index takeover piece bounded",words(minimum,ask,held,wanted),
          z.And(q.ok,q[163]<=held))
    # With Sane side totals, every positive converted piece consumes
    # raw basis. The full-close branch removes the entire row. For a
    # partial close q <= floor(raw*oi/basis), use the two inequalities
    # defining the Euclidean ceiling. The opposite opening is zero.
    for at,n,all_n,r,oi,removed in ((2199,376,208,194,1,390),(2269,397,204,188,4,410)):
        require(lines[at+1:at+3]==[f"if calc{n} == calc{all_n}",f"calc{removed} = calc{r}"]
                and lines[at+5].endswith(f"= (u128(calc{n}) * u128(step_read_{oi+1}) + "
                    f"u128(step_read_{oi} - 1)) / u128(step_read_{oi})"),"takeover ceiling")
    qty,raw,oi,basis,cut = z.Reals("qty raw oi basis cut")
    prove("Index takeover positive raw debit",
          z.And(qty>0,raw>0,oi>0,oi<=basis,qty*basis<=raw*oi,
                (cut-1)*oi<qty*basis,qty*basis<=cut*oi),
          z.And(cut>0,cut<raw+1),"QF_NRA")
    spans = [(913,927),(1074,1078),(1090,1096),(1437,1438),(1453,1475),(1505,1517),
             (2724,2736),(2752,2764),(3189,3201),(3547,3571)]
    body = [s.replace("step_fn1_calc","calc100").replace("step_fn5_calc","calc500")
            for start,stop in spans for s in lines[start:stop]]
    header,units,tl,ts,a,b,c,d = z.Ints("header units tl ts open_l close_l open_s close_s")
    env = {"step_read_35":header,"step_read_36":units,"step_fn0_calc5":tl,
           "step_fn0_calc8":ts,386:a,390:b,406:c,410:d}
    p = block(body,env)
    side = header/256%256
    debit = z.If(side==1,b,d)
    dom = z.And(words(*env.values()),p.ok,debit>0,debit<=units,z.If(side==1,c==0,a==0))
    prove("Index loser contradicts NotSmaller",dom,z.And(
          z.Or(side==1,side==2),p[5006]==units-debit,p[5006]<units))


def not_smaller(tag):
    old,new,side,kept,K,J,entry,mm,floor,lock,prior,owed,paid,change = z.Ints(
          "old new side kept K J entry mm floor lock prior owed paid change")
    # On a retained side, inputs and outputs select the same K. Hence
    # identical entryK implies zero movement by the checked products.
    idx = z.If(side==1,K,J)
    post = z.If(kept==1,K,J)
    move = z.If(idx==entry,0,change)
    gain = least(sub(move,0),MAX-owed)
    fall = least(sub(0,move),MAX)
    booked = prior+gain-fall
    booked_by = z.If(post==entry,prior,booked)
    loss = sub(0,booked_by)
    remaining = sub(lock,sub(0,booked))
    clip = least(least(lock,remaining+paid),mm)
    pre = z.And(words(old,new,K,J,entry,mm,lock,prior,owed,paid),floor>=0,prior<=owed,
                z.Or(side==1,side==2),kept==side,old>0,new>=old,mm>=floor)
    prove("Index bookedBy under NotSmaller "+str(tag),pre,z.And(
          post==idx,booked_by==booked,clip<=mm,least(lock,floor)<=clip+loss))


def verify(tag,t,source):
    require(tag in BOOK and sha256(source.encode()).hexdigest()==PINS[tag][1]
            and t.group_size==16,"offer index binding")
    shape(tag,source)
    lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
    merges = wire(tag,t,lines)
    values = inputs(tag,lines)
    checks = [(loss,(tag,lines,i,row)) for i,row in enumerate(values)]
    checks += [(payment,(tag,lines,values)),(outputs,(tag,lines)),(finish,(tag,lines))]
    if tag==15:
        checks.append((loser,(lines,)))
    checks.append((not_smaller,(tag,)))
    failures = []
    for check,args in checks:
        try:
            check(*args)
        except Exception as e:
            failures.append(e)
    if failures:
        raise ExceptionGroup("Index links "+str(tag),failures)
    return dict(target="NoRugText.LockStays",scope=__doc__,rows=16,
                index_stores=32,merges=merges,formal_equivalence=False,
                history_proved=False)
