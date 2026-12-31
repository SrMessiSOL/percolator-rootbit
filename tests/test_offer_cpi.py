"""Check an owner-bound CPI fragment independently of the order fill."""
from pathlib import Path
from hashlib import sha256
import sys
import json
import z3 as z

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"tools"),str(ROOT/"lean_core")]
from port_offer_cpi import decode,emit_call
import matcher_book


def main(lean,report):
    path=lean/"Percolator"
    modules=[p.read_text() for p in [path/"Core/Impl/TradeWithMatcher.lean",path/"Core/Impl/TradeRecords.lean",
            path/"Core/Program.lean",path/"Records.lean",path/"Layout.lean",path/"MatcherRequest.lean"]]
    info=decode(*modules)
    assert info["selector"]==23 and not info["complete"]
    assert info["fields"]==["flags","marketId","qty","mark","bandBps","makerContracts"]
    assert info["owner_field"]=="Portfolio.matcherCtx"
    root=matcher_book.source()
    roles=[line.split()[1] for line in root.splitlines() if line.startswith("account ") and " remaining " not in line]
    assert roles==["dex","bid","buyer","ask","matcher_program","context","instructions"]
    def fragment(data):
        return "\n".join(emit_call(data,roles,"matcher",count="offered",nonce="nonce",header="header",echo="nonce",error=32))
    code=fragment(info)
    assert root.count(code)==1 and root.count("invoke(")==1
    assert 'account context mut prefix header:u64 nonce:u64 answers:opaque128' in root
    assert 'require ask.matcher == context.key else 35' in root
    assert 'require context.owner == matcher_program.key else 51' in root
    assert 'require offered < 8 else 35' in root
    assert 'account instructions pinned "Sysvar1nstructions1111111111111111111111111"' in root
    assert 'require consumed < offered else 32' in root
    assert f'let answer:u64 = {info["start"]} + consumed * {info["width"]}' in root
    assert 'let quoted:u64 = load64(context, answer)' in root
    assert 'let filled:u64 = load64(context, answer + 8)' in root
    assert info["cap"]==8 and info["metas"]==[(5,True),(3,False),(6,False)]
    for i in range(info["cap"]):
        for j,word in enumerate(["flags","market.number","quantity","market.mark","band","contracts"]):
            assert root.count(f"offer{i}_{j} = {word}\n")==1
    # Bound the payload by the number of offered rows, each exactly six
    # words, and show every complete response fits its 144-byte account.
    offered,consumed=z.Ints("offered consumed")
    check=z.Solver()
    check.add(offered>=0,offered<=info["cap"],consumed>=0,consumed<offered)
    assert check.check()==z.sat
    check.add(z.Or(16+8*offered*len(info["fields"])>400,
               info["start"]+consumed*info["width"]<16,
               info["start"]+consumed*info["width"]+16>144,
               info["opcode"]+offered*info["scale"]!=2+offered*256))
    assert check.check()==z.unsat
    for idx,before,after in [
            (0,"(5, true), (3, false)","(5, true), (3, true)"),
            (0,"(6, false)","(2, false)"),
            (0,"program := 4","program := 3"),
            (0,"Query.requireLamports 5","Query.requireLamports 2"),
            (0,"== a.seq + 1","== a.seq + 2"),
            (0,"answers := 5","answers := 4"),
            (0,"MatcherAt.mark o.mark","MatcherAt.qty o.mark"),
            (5,"16 + 16 * j","24 + 16 * j"),
            (5,"Nat := 144","Nat := 143")]:
        alt=modules.copy()
        assert before in alt[idx],before
        alt[idx]=alt[idx].replace(before,after)
        try:
            decode(*alt)
        except ValueError:
            continue
        raise AssertionError(("unsupported alteration",before))
    alt=modules.copy()
    alt[-1]=alt[-1].replace("8 : UInt64)) + 2","8 : UInt64)) + 3")
    assert "3 + offered * 256" in fragment(decode(*alt))
    info.update(source_sha256=sha256(root.encode()).hexdigest(),fragment=code,
                scope="CPI transport only. External effects, row economics and complete fills excluded.")
    (report/"offer-cpi.json").write_text(json.dumps(info,indent=2)+"\n")
    print("Checked emitted CPI, access flags, 48 word bindings, bounds and 9 negative controls.")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
