"""Concrete checks of source-derived step callbacks, independent of account I/O."""
from pathlib import Path
import sys

sys.path[:0] = [str(Path(__file__).resolve().parent),str(Path(__file__).resolve().parents[1]/"tools")]
from port_offer_scalar import OfferRecords, lower
from test_offer_scalar import execute
from port_compact import lower as shared_lower, compact


def leaves(obj):
    if isinstance(obj,dict):
        for v in obj.values():
            yield from leaves(v)
    elif isinstance(obj,list):
        for v in obj:
            yield from leaves(v)
    else:
        yield obj


def main(ref):
    core = ref/"Percolator/Core/Impl"
    constants = (ref/"Percolator/Layout.lean").read_text()
    modules = ["Trade","TradeWithMatcher","TakeoverProgram","TradeRecords","TradeFill","Portfolio","Settle",
               "TradeStep","TradeBook","TradeMoney","TradeSides","Funding","Takeover"]
    sources = [(core/(n+".lean")).read_text() for n in modules]
    market = dict(mark=1_000_000,imBps=500,mmBps=300,maxContracts=5_000,premium=2**62,fundingOwed=2**62)
    for module in modules[:3]:
        emitter = OfferRecords(sources,constants)
        name = module+".stepCalc"
        args = emitter.bindings(name)
        values = dict.fromkeys(leaves(args),0)
        assert len(values)==len(list(leaves(args)))
        result = emitter.call(name,list(args.values()))
        shared,returned=shared_lower(sources,constants,name,list(args.values()))
        # Model every return value as observable while checking local fusion.
        sinks=[f"let test_result_{j}:u64 = {v}" for j,v in enumerate(leaves(returned))]
        optimized=compact(shared+sinks)
        assert optimized[-len(sinks):]==sinks
        optimized=optimized[:-len(sinks)]
        assert len(optimized)<len(emitter.lines)
        def run(**changes):
            assert changes.keys()<=values.keys(),changes.keys()-values.keys()
            inputs={**values,**changes}
            expected=execute((emitter.lines,result),inputs)
            actual=execute((optimized,returned),inputs)
            assert actual==expected,(name,changes,actual,expected)
            return actual
        if module=="TakeoverProgram":
            values.update({args["r"]["w"][k]:v for k,v in market.items()})
            values.update(s_capT=1_000,s_mmL=30,s_imL=50,x_long=1_000,x_mm=30,x_im=50,
                          asks=1_000,r_w_uL=1_000,r_w_uS=1_000,r_w_cL=1_000,r_w_cS=1_000,r_w_openLegs=2)
            got = run()
            assert isinstance(got,dict),got
            assert got["next"]["capT"]==970 and got["next"]["capL"]==0 and got["next"]["flags"]==1,got
            assert got["took"]["y"]==dict(long=1_000,short=0,entryK=0,unpaid=0,mm=30,im=50,lock=30)
            assert not any(got["took"]["x"].values())
            assert got["took"]["book"]["openLegs"]==2
            assert run(s_slot=1)==("error",106)
            assert run(x_lock=30)==("error",116)
            assert run(s_capT=29)==("error",107)
        else:
            values.update({args["w"][k]:v for k,v in market.items()})
            values.update(o_qty=1_000)
            if module=="Trade":
                values.update(o_price=1_000_000)
                assert run(o_buyerOnly=1)==("error",35)
                assert run(o_qty=0)==("error",103)
                assert run(o_price=1_020_001)==("error",130)
            else:
                values.update(o_buys=1,o_limit=1_000_000,q_price=1_000_000,q_size=1_000)
                assert run(q_size=1_001)==("error",32)
                assert run(o_onlyReduce=1)==("error",35)
                assert run(o_buys=0)["filled"]["a"]["short"]==1_000
            got = run()
            assert isinstance(got,dict),got
            assert got["next"]["counts"]==65537,got
            assert got["filled"]["book"]["openLegs"]==2
            assert got["filled"]["a"]==dict(long=1_000,short=0,entryK=0,unpaid=0,mm=30,im=50,lock=0)
            assert got["filled"]["b"]==dict(short=1_000,long=0,entryK=0,unpaid=0,mm=30,im=50,lock=0)
            assert run(w_mark=0)==("error",32)
            assert run(w_maxContracts=999)==("error",114)
            assert run(s_counts=2**64-1)==("error",34)
            fee = run(w_feeBps=10)
            assert fee["next"]["pT"]==fee["next"]["pM"]==1
            assert fee["filled"]["book"]["fees"]==2
        print(name,"checked on",len(values),"input words,",len(emitter.lines),"initial lines,",len(optimized),"compact lines")
    # Preserve the two specific error codes on checked subtraction.
    settled = lower(sources,constants,"TradeRecords.settled","capital debt freed gets pays".split())
    funds = dict(capital=9,debt=5,freed=2,gets=3,pays=9)
    assert execute(settled,funds)==0
    assert execute(settled,dict(funds,debt=10))==("error",107)
    assert execute(settled,dict(funds,pays=10))==("error",108)
    # The same syntax and method dispatch work for unrelated extended records.
    base = """namespace Base
structure Entry where
  n : UInt64
def getN (e : Entry) : UInt64 := e.n
end Base"""
    child = """namespace Child
structure Counter extends Base.Entry where
  extra : UInt64
def Counter.bump (c : Counter) (d : UInt64) : Scalar Counter := do
  let v ← checkedAdd c.n d
  return { c with n := v }
def Counter.total (c : Counter) : UInt64 :=
  let double (y : UInt64) : UInt64 := y + y
  double (Base.getN c.toEntry) + c.extra
def evaluate (c : Counter) : Scalar UInt64 := do
  return (← c.bump 3).total
end Child"""
    pair = lower([base,child],"","Child.evaluate",[dict(n="n",extra="extra")])
    assert execute(pair,dict(n=4,extra=1))==15
    assert execute(pair,dict(n=2**64-1,extra=0))==("error",34)
    try:
        lower([base,child.replace("c.toEntry","c.toMissing")],"","Child.evaluate",[dict(n="n",extra="extra")])
    except ValueError:
        pass
    else:
        raise AssertionError("accepted an unknown parent projection")


if __name__=="__main__":
    main(Path(sys.argv[1]))
