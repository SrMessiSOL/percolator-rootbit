"""Exercise generated matcher packing before CPI, and the quote reader after it."""
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"tools"),str(ROOT/"tests")]
from port_offer_match import match
from port_offer_scalar import OfferRecords
from test_offer_scalar import execute


def main(ref):
    path=ref/"Percolator"
    core=path/"Core/Impl"
    files=[core/"TradeWithMatcher.lean",core/"TradeRecords.lean",path/"Core/Program.lean",
           path/"Records.lean",path/"Layout.lean",path/"MatcherRequest.lean"]
    texts=[p.read_text() for p in files]
    support=[(core/(n+".lean")).read_text() for n in ("TradeFill","Settle","Portfolio")]
    roles=["dex","bid","buyer","ask","matcher_program","context","instructions"]
    records=OfferRecords([texts[0],texts[1],texts[5],*support],texts[4],34)
    args=records.bindings("TradeWithMatcher.offerCalc")
    order={k:"leg_"+k for k in ("onlyReduce","buys","qty","limit")}
    def generate(inputs):
        return match(*inputs,roles,args["m"],args["q"],order,"slot",support)
    init,offer,between,answer=generate(texts)
    words=[f"offer{i}_{j}" for i in range(8) for j in range(6)]
    packed=["nonce","offered",*words]
    # Supply the original header word, without a live external callee.
    def start(n):
        lines=[s.replace("context.nonce","prior") for s in init]
        return execute((lines,packed),dict(prior=n))
    assert start(2**64-1)==[0]*50
    state=start(6)
    assert state==[7]+[0]*49
    def leaves(x):
        if isinstance(x,dict):
            for v in x.values():
                yield from leaves(v)
        else:
            yield x
    base=dict.fromkeys(leaves(args),0)
    base.update(m_id=44,m_mark=1_000_000,m_imBps=500,m_mmBps=300,m_lastSlot=18,m_maxStale=5,
                m_short_units=18,m_short_contracts=15,q_short=12,leg_onlyReduce=0,
                leg_buys=1,leg_qty=33,leg_limit=4,slot=20)
    def send(row=offer,**changes):
        return execute((row,packed),{**base,**dict(zip(packed,state,strict=True)),**changes})
    assert send(leg_limit=0)==("error",50)
    assert send(m_mmBps=501)==("error",34)
    assert send(q_long=2**64-1)==("error",34)
    assert send(q_short=0,q_long=14)[2:8]==[1+(1<<16),44,33,1_000_000,200,14]
    assert send(q_short=0,leg_buys=0)[2:8]==[0,44,33,1_000_000,200,0]
    def modify(index,old,new):
        edited=texts.copy()
        edited[index]=texts[index].replace(old,new)
        assert edited!=texts,old
        return generate(edited)
    changed=modify(0,"offerCalc o.buys o.qty","offerCalc o.onlyReduce o.qty")[1]
    assert send(changed)[2]==2<<16
    expected=[]
    for i in range(8):
        buys=i%2
        state=send(m_id=44+i,leg_qty=33+i,leg_buys=buys,slot=23+i)
        expected.extend([buys+(int(i>0)<<8)+(2<<16),44+i,33+i,1_000_000,200,10])
        assert state==[7,i+1,*expected,*([0]*(48-len(expected)))]
    assert send()==("error",35)
    assert send(leg_limit=0)==("error",50)
    assert between[:2]==["let head:u64 = 2 + offered * 256","let words:u64 = offered * 6"]
    assert between[2]==("invoke(owner_program(matcher_program, context, ask.matcher), "
                        "[write(context), read(ask), read(instructions)], "
                        "[u64(head), u64(nonce), prefix_words(words, "+", ".join(words)+")])")
    assert between[3:]==["require context.lamports != 0 else 32","require context.header == 1413829197 else 32",
                        "require context.nonce == nonce else 32","var consumed:u64 = 0"]
    assert answer==["require consumed < offered else 32","let quote_at:u64 = 16 + consumed * 16",
                    "let quote_price:u64 = load64(context, quote_at)",
                    "let quote_size:u64 = load64(context, quote_at + 8)","consumed = consumed + 1"]
    for i,old,new in [(5,"makerSide <<< (16","makerSide <<< (24"),
                      (5,"oldPrice : UInt64 := 1","oldPrice : UInt64 := 2"),
                      (0,"o.qty o.limit s.slot m q","o.qty o.limit s.slot m p"),
                      (0,"size o := o.qty","size o := o.limit"),
                      (0,"(price size : UInt64)","(size price : UInt64)"),
                      (0,"MatcherAt.mark o.mark","MatcherAt.mark o.qty"),
                      (0,"(3, false)","(3, true)")]:
        try:
            modify(i,old,new)
        except (KeyError,ValueError):
            continue
        raise AssertionError("unsupported matcher callback accepted "+old)
    print("Matcher buffer checked for 0..8 rows, stale flags, side, rounding, wrap, rejection, CPI and quote layout")


if __name__=="__main__":
    main(Path(sys.argv[1]))
