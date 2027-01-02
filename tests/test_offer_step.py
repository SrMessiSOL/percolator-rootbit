"""Exercise positioned PerAnswer fragments and their two real Writes chains."""
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"tools"),str(ROOT/"tests")]
from port_cli import clean,records
from port_offer_scalar import lower
from port_offer_step import generate,word_expressions
from test_offer_scalar import execute


def main(lean,report):
    root=lean/"Percolator"
    impl=root/"Core/Impl"
    def module(name):
        return (impl/(name+".lean")).read_text()
    shared=module("TradeRecords")
    support=[module(n) for n in ("TradeFill","Portfolio","Settle","TradeStep","TradeBook",
                                 "TradeMoney","TradeSides","Funding","Takeover")]
    dispatcher=(root/"Core/Program.lean").read_text()
    schema=(root/"Records.lean").read_text()
    constants=(root/"Layout.lean").read_text()
    types=records(clean(schema))
    slots=[0,48,56,64,72,80,88]
    book=[320,336,328,344,360,368,376,384,352,400,296,440,448]
    # Execute the source's actual packed side and units expressions in isolation.
    offsets,src,helper=word_expressions(clean(shared),"positionWords","Leg",types)
    assert offsets==slots
    bindings={k:"p_"+k for k in "long short entryK unpaid mm im lock".split()}
    pair=lower([src,*support],constants,helper,[bindings])
    for a,b,head in [(0,0,1),(31,0,257),(0,29,513)]:
        values=dict(p_long=a,p_short=b,p_entryK=4,p_unpaid=8,p_mm=12,p_im=17,p_lock=6)
        assert execute(pair,values)==[head,a+b,4,8,12,17,6]
    offsets,src,helper=word_expressions(clean(shared),"bookWords","Market",types)
    assert offsets==book
    market=dict(long=dict(k="42",contracts="1",units="2"),short=dict(k="41",contracts="3",units="4"),
                pool=dict(cash="5",insurance="6",owed="7",lent="8"),openLegs="9",fees="10",premium="11",
                premiumSlot="12",fundingOwed="13")
    assert execute(lower([src,*support],constants,helper,[market]),{})==list(range(1,14))
    changed=shared.replace("Rec.Leg.cachedMmOff x.mm","Rec.Leg.cachedImOff x.mm")
    assert changed!=shared
    try:
        word_expressions(clean(changed),"positionWords","Leg",types)
    except ValueError:
        pass
    else:
        raise AssertionError("overlapping writes accepted")
    results={}
    for name,tag,ports,order,answer in [
        ("Trade",11,[1,2],dict(buyerOnly="b",sellerOnly="s",qty="amount",price="limit_price"),None),
        ("TakeoverProgram",15,[2,1],"amount",None),
        ("TradeWithMatcher",23,[1,3],dict(onlyReduce="r",buys="b",qty="amount",limit="limit_price"),
         dict(price="matched_price",size="matched_size"))]:
        handler=module(name)
        fields=("capT lockT mmT imT capL lockL mmL imL gains other slot flags" if tag==15
                else "dT fT gT pT counts dM fM gM pM slot credT credM")
        state={k:"prior_"+k for k in fields.split()}
        options=dict(market="book",parties=("first","second"),bases=("slot_a * 96","base_b"),
                     state=state,order=order,answer=answer,aliases=dict(magic="marker",maxFrontBps="lend",
                     oiLong="longs",tradeFeeBps="fee",liqFeeBps="liquidation"))
        def emit(handler,**kw):
            return generate(handler,shared,dispatcher,schema,constants,support,lower,**{**options,**kw})
        row=emit(handler)
        assert row["selector"]==tag and row["table_indices"]==ports
        assert not row["generated"] and not row["formal_equivalence"]
        assert row["next"]=={k:"step_carry_"+k for k in state}
        assert row["calls"][:3]==["TradeRecords.positionOf"]*2+[name+".stepCalc"]
        assert [x["offset"] for x in row["loads"]]==[
            304,320,336,312,328,344,360,368,376,384,352,400,296,280,208,216,256,0,232,248,240,272,288,440,448,
            *([288,264,224] if tag==15 else []),*slots,*slots]
        expected=[(k,v) for k,offsets in [("book",book),("first",slots),("second",slots)] for v in offsets]
        assert [(x["role"],x["offset"]) for x in row["writes"]]==expected
        lines=row["lines"]
        emitted="\n".join(lines)
        assert "u64(book.marker)" in emitted and "u64(book.lend) * 281474976710656" in emitted
        assert "let step_row_0:u64 = 136 + step_tail_0" in lines
        assert "let step_row_1:u64 = 136 + base_b" in lines
        assert lines[-27].startswith("book.longs = ")
        assert lines[-14].startswith("store64(tail(first), step_tail_0 + 0, ")
        assert lines[-1].startswith("store64(tail(second), base_b + 88, ")
        assert all("store64(" not in x and not x.startswith("book.") for x in lines[:-27])
        assert ("matched_size" in emitted)==(tag==23)
        assert ("book.liquidation" in emitted)==(tag==15)
        for change in [dict(aliases={"reserved":"status"}),dict(bases=("bad * 8","base_b")),
                       dict(answer=None if answer else {}),dict(state={})]:
            try:
                emit(handler,**change)
            except ValueError:
                continue
            raise AssertionError("bad bindings accepted "+repr(change))
        row["lines_sha256"]=sha256(emitted.encode()).hexdigest()
        row["line_count"]=len(row.pop("lines"))
        results[tag]=row
        print("Positioned PerAnswer",tag,len(row["writes"]),"word writes",row["lines_sha256"])
    (report/"offer-step.json").write_text(json.dumps(results,indent=2)+"\n")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
