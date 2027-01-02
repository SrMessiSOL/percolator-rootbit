"""Match generated instruction row decoders against the active group programs."""
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"tools"),str(ROOT/"lean_core")]
from port_offer import inspect_offer,emit
import matcher_book


def main(lean,report):
    impl=lean/"Percolator/Core/Impl"
    common=[p.read_text() for p in (impl/"TradeRecords.lean",impl.parent/"Program.lean",
                                    impl.parent.parent/"Records.lean",impl.parent.parent/"Layout.lean")]
    results={}
    for name,tag,roles,signers,indices,answer in (
           ("Trade",11,5,[3,4],[1,2],0),("TakeoverProgram",15,4,[3],[2,1],0),
           ("TradeWithMatcher",23,7,[2],[1,3],16)):
        src=(impl/(name+".lean")).read_text()
        row=inspect_offer(src,*common)
        assert not row["generated"] and row["selector"]==tag and len(row["unresolved"])==4
        assert (row["fixed"],row["signers"],row["table_indices"],row["answer_bytes"])==(roles,signers,indices,answer)
        assert (row["record_size"],row["capacity"],row["table_stride"])==(472,16,96)
        if tag==11:
            snippets=[emit(row,"i",dict(buyerOnly="buyer_reduce",sellerOnly="seller_reduce",qty="quantity",price="limit_price"),at="at")]
            program=(ROOT/"lean_core/trade_book.root").read_text()
        elif tag==15:
            snippets=[emit(row,i,dict(value=n)) for i,n in [("j","request"),("b","amount")]]
            program=(ROOT/"lean_core/takeover.root").read_text()
        else:
            snippets=[emit(row,"i",dict(onlyReduce="only_reduce",buys="taker_buys",qty="quantity",limit="limit_price"),
                           at="at",mutable=("qty","limit"))]
            program=matcher_book.source()
        clean=[s.strip() for s in program.splitlines()]
        fixed=[s for s in clean if s.startswith("account ") and " remaining " not in s]
        assert len(fixed)==roles and [i for i,s in enumerate(fixed) if "signer" in s.split()]==signers
        assert "require tag == "+str(tag)+" else 50" in clean
        for snippet in snippets:
            assert "\n".join(snippet) in "\n".join(clean),snippet
        for old,new in [("legFirst := 1","legFirst := 2"),(" 96 (Rec."," 88 (Rec."),
                         ("Query.signer ","Query.signer 9"),("⟨reads, asks,","⟨unknown, asks,")]:
            assert old in src
            try:
                inspect_offer(src.replace(old,new),*common)
            except ValueError:
                continue
            raise AssertionError("unsupported change accepted "+old)
        if tag!=15:
            changed=common[0].replace("LegAt.price : UInt64 := 10","LegAt.price : UInt64 := 9")
            assert changed!=common[0]
            try:
                inspect_offer(src,changed,*common[1:])
            except ValueError:
                pass
            else:
                raise AssertionError("overlap accepted")
        row["decoders"]=snippets
        results[tag]=row
        print("Partial OfferCall",tag,"wire fields",row["fields"],"callbacks pending",row["unresolved"])
    (report/"offer-partial.json").write_text(json.dumps(results,indent=2)+"\n")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
