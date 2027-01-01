"""Specialize the unrolled transition itself to the offer audit examples.

All conditions, including implicit arithmetic, reads and stores, come from
the typed execution. Vary both entry balances over their entire stated
domain. For 23 vary the reply status, reported size, rent, owner and nonce.
The order and position shapes below are witnesses, not general hypotheses.
"""
import z3 as z

from backing_invariants import MAX, prove, require, words
from current_offer_witness import initial, portfolio, position, Q, MARK, PRICE, MM, IM, DIFF, FEE
from rb.bounded_paths import read_bytes


def data(items):
    a = z.K(z.IntSort(),z.IntVal(0))
    for offset,size,value in items:
        for i in range(size):
            byte = (value>>(8*i))&255
            if byte:
                a = z.Store(a,offset+i,byte)
    return a


def unroll(tag,t,reduce=False):
    n = 1 if tag==15 or reduce else 2
    state = initial(tag,n)
    wire = [(0,1,tag)]
    amount,other = z.Ints("first_free second_free")
    if tag==15:
        portfolio(state,"taker",43,amount)
        portfolio(state,"loser",44,0,1,50)
        wire.append((1,8,MAX))
        size = 9
        domain = z.And(words(amount),amount+50<=MAX)
        possible = amount+50>=IM
        result = [("taker",amount+50-MM,1,1),("loser",0,0,0)]
        portfolios = ("taker","loser")
    else:
        portfolios = ("bid","ask")
        portfolio(state,"bid",43,amount,2,MM)
        portfolio(state,"ask",44,other,1,MM,46 if tag==23 else 0)
        wire.extend([(1,1,1),(2,1,1),(3,8,Q),(11,8,MARK if tag==23 else 0)])
        size = 1+18*n
        domain = z.And(words(amount,other),amount+other+2*MM+DIFF+2*FEE<=MAX)
        if reduce:
            possible = z.BoolVal(True)
            result = [("bid",amount+MM,0,0),("ask",other+MM,0,0)]
        else:
            wire.extend([(19,1,0),(20,1,0),(21,8,12000 if tag==23 else Q),(29,8,PRICE)])
            buyer,seller = (("bid",amount),("ask",other)) if tag==11 else (("ask",other),("bid",amount))
            cost,gain = FEE+DIFF,DIFF-FEE
            possible = z.And(buyer[1]+MM>=cost+IM,seller[1]+MM+gain>=IM)
            result = [(buyer[0],buyer[1]-cost,2,1),(seller[0],seller[1]+gain,2,2)]
    subs = [(t.wire,data(wire))]
    if tag==23:
        state.update({"context.key":46,"context.owner":45,"context.size":144,
                      "context.nonce":MAX,"context.lamports":1})
        call, = t.calls
        code,owner,rent,reported,returned = z.Ints("result owner rent reported returned")
        domain = z.And(domain,words(code,rent,reported,returned),owner>=0,owner<2**256)
        possible = z.And(possible,code==0,rent!=0,reported==144,returned==0)
        reply = data([(-144,8,0x5445524D),(-128,8,MARK),(-120,8,Q),(-112,8,PRICE),(-104,8,Q)])
        # Vary the echoed number by writing each of its eight bytes.
        from rb.bounded_paths import write_bytes
        reply = write_bytes(reply,z.IntVal(-136),returned,8)
        subs.extend([(call["status"],code),(call["reported"],reported),
                     (t.env["context.lamports"],rent),(t.env["context.size"],z.IntVal(144)),
                     (t.env["context.owner"],owner),(t.memory["context"],reply)])
        # Apply the store/load identity proved by current_offer_state.memory
        # to the exact eight bytes of the returned number.
        require(z.eq(t.env["context.nonce"],read_bytes(t.memory["context"],z.IntVal(-136),8)),
                "reply nonce offset")
        subs.append((t.env["context.nonce"],returned))
    scalars = {"@wire_length":size,"@clock":400 if reduce else 100,"@count":n,"@program":42}
    for idx,(role,account) in enumerate(t.roles.items()):
        src = "book"+str(int(role[7:-1])+1) if role.startswith("market[") else role
        defaults = {"key":1000+idx,"owner":42 if "owned" in account.flags else 0,
                    "size":t.prefix[role],"lamports":1}
        if account.pinned:
            defaults["key"] = int.from_bytes(account.pinned,"little")
        for field in set(defaults)|t.layout[role].keys():
            key = role+"."+field
            scalars[key] = state.get(src+"."+field,defaults.get(field,0))
        if role in portfolios or role=="context":
            raw = t.entry_memory[role]
            while z.is_store(raw):
                raw = raw.arg(0)
            rows = [(i-136,8,state[role,i]) for i in range(136,904,8)] if role in portfolios else []
            subs.append((raw,data(rows)))
            if role in portfolios:
                # Read the exact entry word before any byte update. The
                # remaining prefix fields occupy disjoint ranges.
                require(t.layout[role]["cash"]==(104,"u64") and t.prefix[role]==136,
                        "cash offset")
                word = read_bytes(t.entry_memory[role],z.IntVal(104)-136,8)
                cash = scalars[role+".cash"]
                subs.append((word,z.IntVal(cash) if type(cash)==int else cash))
    for key,x in t.initial.items():
        if key=="tag":
            continue
        v = scalars[key]
        subs.append((x,z.IntVal(v) if type(v)==int else v))
    after = []
    for role,cash,number,side in result:
        for field,v in zip(("cash","locked","mm","im"),(cash,MM if side else 0,
                           MM if side else 0,IM if side else 0),strict=True):
            after.append(t.env[role+"."+field]==v)
        for i in range(8):
            row = position(number,side,MM) if side and i==0 else [0]*12
            for j,word in enumerate(row):
                after.append(read_bytes(t.memory[role],z.IntVal(i*96+j*8),8)==word)
    for i in range(n):
        prefix = f"market[{i}]."
        size = Q if tag==15 or i else 0
        for field in ("oiLong","oiShort","rawBasisLong","rawBasisShort"):
            after.append(t.env[prefix+field]==size)
        after.extend([t.env[prefix+"activeLegs"]==(2 if size else 0),
                      t.env[prefix+"rewardAccrued"]==(2*FEE if i else 0)])
    label = "Offer "+str(tag)+(" reduction" if reduce else "")+" typed"
    accept = z.simplify(z.substitute(t.ok,*subs))
    effect = z.simplify(z.substitute(z.And(*after),*subs))
    # Store/Select and K must use array theory even when simplification
    # leaves a single symbolic byte address in a branch.
    def reduce_arrays(term):
        opts = {"blast_select_store":True,"expand_select_store":True,"expand_select_ite":True}
        params = z.Tactic("simplify").param_descrs()
        names = {params.get_name(i) for i in range(params.size())}
        return z.simplify(term,**{k:v for k,v in opts.items() if k in names})
    accept = reduce_arrays(accept)
    effect = reduce_arrays(effect)
    prove(label+" admission on witness family",domain,accept==possible,"QF_AUFLIA")
    prove(label+" both complete tables and markets",z.And(domain,possible),effect,"QF_AUFLIA")
    return label
