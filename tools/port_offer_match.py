"""Generate an owner-bound, word-framed matcher exchange from an OfferCall.

The caller validates fixed accounts and encloses each row fragment in the
nonzero request branch of its respective pass. An empty request still sends
the header and checks the response. Rows are consumed in request order.
"""
import re
from port_cli import clean,require
from port_offer import inspect_offer,one
from port_offer_cpi import decode,emit_call
from port_offer_scalar import OfferRecords
from port_offer_views import declaration,members,namespace
from port_records import identifier


class RequestRecords(OfferRecords):
    def fresh(self):
        return "request_"+super().fresh()


def match(handler,shared,dispatcher,schema,constants,wire,roles,view,position,order,slot,support):
    """Return (init, offer, between, answer) as four lists of Rootbit statements."""
    shape=inspect_offer(handler,shared,dispatcher,schema,constants)
    plan=decode(handler,shared,dispatcher,schema,constants,wire)
    require(len(roles)==shape["fixed"] and plan["owner_field"]=="Portfolio.matcherCtx","matcher account layout")
    src,defs=map(clean,(handler,wire))
    reader,ask,_,_=shape["unresolved"]
    reads,asks=declaration(src,reader),declaration(src,ask)
    require(members(src,"Quote")=={"price":"UInt64","size":"UInt64"}
            and list(members(src,"Quote"))==["price","size"],"unsupported quote record")
    require(set(order)=={k for k,_,_ in shape["fields"]},"incomplete order bindings")
    require(one(r"\bsize (\w+) := \1\.(\w+)$",reads)[2]=="qty","unexpected request predicate")
    target=plan["answer"]
    one(r"\bQuery\.requireLamports "+str(target)+r"\b",reads)
    one(r"← Query\.word "+str(target)+r" \(UInt64\.ofNat MatcherAnswerAt\.number\)⟩",reads)
    one(r"^abbrev MatcherAnswerAt\.number : Nat := 8\s*$",defs)
    # The packer is lowered by the scalar compiler, not copied from the
    # reference ELF. Require the three byte lanes to agree with its reader.
    packer=declaration(defs,"MatcherRequest.flagsWord")
    lanes=re.fullmatch(r"\((\w+) (\w+) (\w+) : UInt64\) : UInt64 := \1 \+ "
                       r"\(\2 <<< \((\d+) : UInt64\)\) \+ \(\3 <<< \((\d+) : UInt64\)\)",packer)
    require(lanes and len(set(lanes.group(1,2,3)))==3,"unsupported row flags")
    for name,shift in zip(("takerBuys","oldPrice","makerSide"),[0,int(lanes[4]),int(lanes[5])]):
        at=one(r"^abbrev MatcherAt\."+name+r" : UInt64 := (\d+)\s*$",defs)
        require(shift==8*int(at[1])<64,"inconsistent row byte lane")
    require(0<int(lanes[4])<int(lanes[5]),"overlapping flag lanes")
    # Follow the Lean offer lambda. Only the maker position is in scope,
    # and the carried slot must be read from the supplied first-pass state.
    cb=one(r"\boffer (\w+) _ (\w+) (\w+) _ (\w+) := (\w+) ([\w. ]+?) offerWords ",asks)
    st,leg,market,maker,fn,expressions=cb.groups()
    require(len({st,leg,market,maker})==4,"shadowed request parameters")
    env={st:{"slot":identifier(slot)},leg:order,market:view,maker:position}
    args=[]
    for expr in expressions.split():
        path=expr.split(".")
        require(len(path)<=2 and path[0] in env,"unbound offer expression")
        value=env[path[0]]
        if len(path)==2:
            require(path[1] in value,"unbound offer projection")
            value=value[path[1]]
        args.append(value)
    require(args[-2:]==[view,position],"wrong market or maker binding")
    one(r"\bMatcherRequest\.flagsWord ",declaration(src,fn))
    emit=RequestRecords([handler,shared,wire,*support],constants,34)
    result=emit.call(namespace(src).split(".")[-1]+"."+fn,args)
    require(isinstance(result,dict) and set(result)==set(plan["fields"]) and
            len(result)==len(plan["fields"]),"incomplete request record")
    context=roles[target]
    width=len(plan["fields"])
    init=["var nonce:u64 = 0",f"if {context}.nonce != 18446744073709551615",
          f"    nonce = {context}.nonce + 1","end","var offered:u64 = 0"]
    init.extend(f"var offer{i}_{j}:u64 = 0" for i in range(plan["cap"]) for j in range(width))
    offer=[f'require offered < {plan["cap"]} else 35',*emit.lines]
    for i in range(plan["cap"]):
        offer.append(f"if offered == {i}")
        offer.extend(f"    offer{i}_{j} = {result[name]}" for j,name in enumerate(plan["fields"]))
        offer.append("end")
    offer.append("offered = offered + 1")
    between=emit_call(plan,roles,"matcher",count="offered",nonce="nonce",header="header",echo="nonce",error=32)
    between.append("var consumed:u64 = 0")
    answer=["require consumed < offered else 32",
            f'let quote_at:u64 = {plan["start"]} + consumed * {plan["width"]}',
            f"let quote_price:u64 = load64({context}, quote_at)",
            f"let quote_size:u64 = load64({context}, quote_at + 8)",
            "consumed = consumed + 1"]
    return init,offer,between,answer
