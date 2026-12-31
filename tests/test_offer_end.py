"""Run isolated generated OfferCall end stages in LiteSVM under the unified compiler."""
from pathlib import Path
from struct import pack,pack_into
import sys

from solders.account import Account
from solders.instruction import AccountMeta,Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import InstructionErrorCustom,TransactionErrorInstructionError

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"tools"),str(ROOT/"tests")]
from toolchain import use_rootbit
use_rootbit()
from rb.dispatch import bundle
from port_cli import clean
from port_offer_views import members
from port_offer_end import generate


def scenario(module,sources,constants,schema,report):
    own=module if "def atEnd " in clean(sources[module]) else "TradeRecords"
    def bindings(record,prefix):
        return {k:prefix+str(i) for i,k in enumerate(members(clean(sources[own]),record))}
    state,reads=bindings("St","stored"),bindings("Read","prior")
    roles=["party0","party1"]
    masks=["changed0","changed1"]
    def fragment(s):
        return generate(s,constants,schema,module,state,reads,roles,masks)
    code=fragment(sources)
    inputs=[*state.values(),*reads.values(),*masks]
    fields="marker:u32 reserved:u32 exchange:pubkey holder:pubkey matcher:pubkey cash:u64 locked:u64 mm:u64 im:u64"
    harness=["program final_pass","checked integers","input tag:u8 "+" ".join(k+":u64" for k in inputs),
             *(f"account {name} mut owned prefix {fields}" for name in roles),
             "require tag == 1 else 50",*(f"require data_len({name}) == 904 else 32" for name in roles),
             *code,"accept"]
    src="\n".join(harness)+"\n"
    if report:
        (report/("end-"+module+".root")).write_text(src)
    image=bundle([(1,src)],decode_first=True,typed_ranges=True,record_bounds=True,register_alloc=True)
    vm=LiteSVM().with_transaction_history(0)
    pid,a,b=(Pubkey.new_unique() for _ in range(3))
    payer=Keypair()
    vm.airdrop(payer.pubkey(),10**9)
    vm.add_program(pid,image)
    first,second=bytearray(904),bytearray(904)
    for buf,pos,raw,unpaid,mm,im,lock in [(first,0,20,0,8,10,1),(first,1,0,0,0,0,0),
                                        (first,7,6,0,3,7,3),(second,7,0,5,2,3,1)]:
        off=136+pos*96
        pack_into("<Q",buf,off,1)
        pack_into("<6Q",buf,off+48,raw,0,unpaid,mm,im,lock)
    trade="counts" in state
    defaults=dict(capT=18,capM=10,capL=10,len=9,flags=65537,counts=65537,dT=3,fT=2,gT=5,pT=4)
    def run(error=None,*,left=first,right=second,order=(0x21,8),**edits):
        assert set(edits)<=set(state)|set(reads)
        values={**defaults,**edits}
        args=[values.get(k,0) for k in [*state,*reads]]+list(order)
        data=pack("<B"+"Q"*len(args),1,*args)
        before=[Account(10**8,bytes(x),pid) for x in [left,right]]
        for k,v in zip([a,b],before):
            vm.set_account(k,v)
        ix=Instruction(pid,data,[AccountMeta(k,False,True) for k in [a,b]])
        tx=Transaction.new_signed_with_payer([ix],payer.pubkey(),[payer],vm.latest_blockhash())
        receipt=vm.send_transaction(tx)
        after=[vm.get_account(k) for k in [a,b]]
        if error is not None:
            assert isinstance(receipt,FailedTransactionMetadata),(module,error,receipt)
            assert receipt.err()==TransactionErrorInstructionError(0,InstructionErrorCustom(error)),receipt
            assert after==before,"partial writes survived rejection"
            return
        assert not isinstance(receipt,FailedTransactionMetadata),receipt
        return [x.data for x in after]
    expected=[bytearray(first),bytearray(second)]
    expected[0][232:328]=bytes(96)
    if trade:
        pack_into("<Q",expected[0],224,8)
        pack_into("<Q",expected[1],224+7*96,2)
        pack_into("<4Q",expected[0],104,11,11,11,17)
        pack_into("<4Q",expected[1],104,9,2,2,3)
        run(106,counts=65537+(1<<32))
        run(106,counts=65537+(1<<33))
        run(107,dT=19)
        run(108,pT=30)
        run(34,fT=2**64-1)
        run(107,capT=10)
        assert run(capT=10,credT=3)[0][104:136]==pack("<4Q",3,11,11,17)
    else:
        pack_into("<4Q",expected[0],104,18,4,11,17)
        pack_into("<4Q",expected[1],104,10,1,2,3)
        run(35,flags=65536)
        run(50,len=8)
    assert run()==list(map(bytes,expected)),module
    run(35,order=(0x19,8))
    if trade:
        # Only three units of cash. The row that occurs first in the
        # wire order must receive all three regardless of its slot.
        scarce=bytearray(first)
        pack_into("<Q",scarce,224+7*96,0)
        def balances(sequence):
            a,_=run(left=scarce,order=(sequence,8),capT=3,dT=0,fT=0,gT=0,pT=0,counts=0)
            return tuple(int.from_bytes(a[pos:pos+8],"little") for pos in (224,224+7*96))
        assert balances(0x18)==(1,3)
        assert balances(0x81)==(4,0)
    wrap=bytearray(first)
    pack_into("<Q",wrap,224+7*96,2**64-1)
    run(34,left=wrap)
    def change(unit,old,new):
        edited=sources[unit].replace(old,new)
        assert edited!=sources[unit],old
        return {**sources,unit:edited}
    for unit,old,new in [("TradeRecords","cachedMmOff.toNat","cachedImOff.toNat"),
                         (own,"t.unpaid == 0","t.unpaid == 4"),
                         (own,"headWords c.capT c.lockT","headWords c.lockT c.capT")]:
        assert fragment(change(unit,old,new))!=code,old
    for unit,old,new in [(own,"topUp := some topUp","topUp := none"),
                         (own,"takerSums := legSums","takerSums := unknown"),
                         ("TradeRecords","Rec.Leg.cachedImOff.toNat","Rec.Leg.unknownOff.toNat"),
                         (own,"makerHead c := headWords","makerHead c := missing")]:
        try:
            fragment(change(unit,old,new))
        except (KeyError,ValueError):
            continue
        raise AssertionError("unsupported end callback accepted "+old)
    print(module,"isolated end pass in LiteSVM, both headers, full slot bytes, errors and rollback checked")


def main(ref,report=None):
    path=ref/"Percolator"
    impl=path/"Core/Impl"
    names=["Trade","TradeWithMatcher","TakeoverProgram","TradeRecords","TradeFill","Settle","Portfolio"]
    sources={n:(impl/(n+".lean")).read_text() for n in names}
    for n in names[:3]:
        scenario(n,sources,(path/"Layout.lean").read_text(),(path/"Records.lean").read_text(),report)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
