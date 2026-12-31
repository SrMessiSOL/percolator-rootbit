"""Use actual imported CPI schemas with independent resolved bindings."""

import json
import sys
from pathlib import Path
import subprocess
from copy import deepcopy

def exercise(folder,compiler,pin):
    commit=subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()
    assert commit==pin
    port=Path(__file__).resolve().parents[1]
    sys.path[:0]=[str(port/"tools"),str(compiler)]
    from kernel_cpi import CpiContracts,emit_transaction_invoke,emit_positional_invoke,TOKEN
    from kernel_accounts import bind_account_origins
    from rb import ir
    from rb.compiler import compile_program
    from rb.semantics import analyze
    from hashlib import sha256
    graph=json.loads((folder/"core-kernel.json").read_text())
    entries=json.loads((folder/"effect-plan.json").read_text())["entries"]
    calls=[c for e in entries for c in e["cpi_contracts"]]
    assert len(calls)==8 and all(not c["machine_certified"] for c in calls)
    assert sum(bool(c["signer_seeds"]) for c in calls)==4
    bytag={e["selector"]:e for e in entries}
    for tag in (6,7,8,9,21,24,25):
        c,=bytag[tag]["cpi_contracts"]
        assert [(m["writable"],m["signer"]) for m in c["metas"]]==[
            (True,"none"),(False,"none"),(True,"none"),(False,"pda" if c["signer_seeds"] else "transaction")]
        assert [p["kind"] for p in c["payload"]]==["u8","u64","u8"] and c["payload"][0]["literal"]==12
    # Positional bindings derived from the actual DAG, not the selector.
    for entry in entries:
        for c in entry["cpi_contracts"]:
            origins=c["account_origins"]
            assert origins["status"]=="conditional" and not origins["machine_certified"],origins
            tag=entry["selector"]
            program=origins["program"]["account_index"]
            roles=[m["account_index"] for m in origins["metas"]]
            key_origins=[k["origin"]["account_index"] for k in origins["key_pointers"]]
            if tag==0: assert (program,roles,key_origins)==(4,[3,2],[3])
            elif c["signer_seeds"]:
                assert (program,roles,key_origins)==(6,[5,4,3,5],[0])
                assert origins["repeated_meta_roles"]==[{"role":3,"same_as":0}]
            else: assert (program,roles,key_origins)==(6,[3,4,5,2],[])
            print("Source CPI positions",tag,program,roles,key_origins,origins["repeated_meta_roles"])
    # Removing a cursor's immediately preceding nonduplicate check must
    # leave the downstream bindings unresolved, rather than infer positions
    # from account variable names or CPI argument order.
    modified=deepcopy(bytag[6])
    modified["steps"]=[r for r in modified["steps"] if not (r.get("callee")=="LeanSVM.AccountView.requireNonDup" and r["id"]=="v3")]
    bind_account_origins(graph,modified)
    assert modified["cpi_contracts"][0]["account_origins"]["status"]=="unresolved"

    # Independent binding fixtures: actual importer descriptions, not
    # Percolator's concrete account/data binding. Validate with unified compiler.
    def fixture(contract,values,prefix,expected):
        def bind(ref,kind):
            return next((v for r,k,v in values if r==ref and k==kind),None)
        stmt=emit_transaction_invoke(contract,bind)
        assert stmt==expected,stmt
        source=prefix+stmt+"\naccept\n"
        result=analyze(source)
        assert len(result.invocations)==1
        image=compile_program(ir.encode(source))[0]
        assert len(image)>120
        print("Resolved CPI fixture",sha256(image).hexdigest(),stmt)
        return image
    c,=bytag[6]["cpi_contracts"]
    prefix=f"""program voucher
checked integers
input amount:u64 precision:u8
account debit mut
account mint
account credit mut
account operator signer
callee spl "{TOKEN}"
"""
    values=[(c["program"],"account","spl")]+[(m["account"],"account",name) for m,name in zip(c["metas"],("debit","mint","credit","operator"),strict=True)]
    values += [(c["payload"][1]["ref"],"u64","amount"),(c["payload"][2]["ref"],"u8","precision")]
    transfer_image=fixture(c,values,prefix,"invoke(spl, [write(debit), read(mint), write(credit), sign(operator)], [u8(12), u64(amount), u8(precision)])")
    c,=bytag[0]["cpi_contracts"]
    prefix=f"""program register_token
checked integers
input tag:u8
account destination mut
account mint
account beneficiary
callee spl "{TOKEN}"
"""
    values=[(c["program"],"account","spl"),(c["metas"][0]["account"],"account","destination"),
            (c["metas"][1]["account"],"account","mint"),(c["payload"][1]["ref"],"pubkey_ptr","beneficiary.key")]
    init_image=fixture(c,values,prefix,"invoke(spl, [write(destination), read(mint)], [u8(18), pubkey(beneficiary.key)])")
    # Init has no unresolved scalar operands: lower its actual positional
    # key origin (destination's own key) to ordinary Rootbit without
    # binding any source argument by hand. This fixture only invokes CPI;
    # it is not the whole application entry.
    stmt=emit_positional_invoke(c,{i:f"slot{i}" for i in range(5)})
    assert stmt=="invoke(slot4, [write(slot3), read(slot2)], [u8(18), pubkey(slot3.key)])",stmt
    positional=f"""program positional_init
checked integers
input tag:u8
account slot0
account slot1
account slot2
account slot3 mut
callee slot4 "{TOKEN}"
{stmt}
accept
"""
    assert len(analyze(positional).invocations)==1
    positional_image=compile_program(ir.encode(positional))[0]
    # Transfer account roles lower, but amount/decimals cannot be guessed.
    try:emit_positional_invoke(bytag[6]["cpi_contracts"][0],{i:f"slot{i}" for i in range(7)})
    except ValueError as exc:assert "unresolved CPI operand" in str(exc)
    else:raise AssertionError("unresolved source scalar accepted")
    try:
        emit_transaction_invoke(bytag[7]["cpi_contracts"][0],lambda *_:None)
    except ValueError as exc: assert "PDA seed lowering" in str(exc)
    else: raise AssertionError("PDA terms must not fall back")
    # Remove the preceding check from a real normalized call sequence.
    def strip(steps):
        result=[]
        for row in steps:
            if row["kind"]=="cpi-check": continue
            if row["kind"]=="branch":
                for arm in ("then","otherwise"):row[arm]["steps"]=strip(row[arm]["steps"])
            result.append(row)
        return result
    try: CpiContracts(graph).collect(strip(deepcopy(bytag[6]["steps"])))
    except ValueError as exc: assert "earlier check" in str(exc)
    else: raise AssertionError("missing check accepted")
    replay(transfer_image,init_image,TOKEN,positional_image)
    print("Eight actual CPI descriptors, two independent resolved invoke builds; missing check and unresolved PDA rejected.")
    print("No Core CPI machine semantics certified.")
def replay(transfer_image,init_image,token_id,positional_image):
    """Independent signed local bank receipts and state; no network or real funds."""
    from struct import pack,unpack_from
    from solders.account import Account
    from solders.instruction import AccountMeta,Instruction
    from solders.keypair import Keypair
    from solders.litesvm import LiteSVM
    from solders.pubkey import Pubkey
    from solders.transaction import Transaction
    from solders.transaction_metadata import FailedTransactionMetadata

    spl=Pubkey.from_string(token_id)
    pid=Pubkey.new_unique()
    mint,src,dst=Pubkey.new_unique(),Pubkey.new_unique(),Pubkey.new_unique()
    payer,operator=Keypair(),Keypair()
    vm=LiteSVM().with_transaction_history(0)
    vm.airdrop(payer.pubkey(),10**9)
    vm.airdrop(operator.pubkey(),10**7)
    vm.add_program(pid,transfer_image)
    mint_data=bytes(36)+pack("<QBB",100,6,1)+bytes(36)
    vm.set_account(mint,Account(10**7,mint_data,spl))
    def token_data(owner,amount):
        return bytes(mint)+bytes(owner)+pack("<Q",amount)+bytes(36)+b"\x01"+bytes(56)
    before_src=Account(10**7,token_data(operator.pubkey(),80),spl)
    before_dst=Account(10**7,token_data(payer.pubkey(),20),spl)
    def reset():
        vm.set_account(src,before_src);vm.set_account(dst,before_dst)
    def instruction(n,d=6):
        return Instruction(pid,pack("<QB",n,d),[AccountMeta(src,False,True),AccountMeta(mint,False,False),
                      AccountMeta(dst,False,True),AccountMeta(operator.pubkey(),True,False),AccountMeta(spl,False,False)])
    def send(ixs,signers):
        tx=Transaction.new_signed_with_payer(ixs,payer.pubkey(),signers,vm.latest_blockhash())
        return tx,vm.send_transaction(tx)
    def check_receipt(tx,meta,roles,data):
        inner=[x for group in meta.inner_instructions() for x in group]
        assert len(inner)==1 and inner[0].stack_height()==2
        call=inner[0].instruction();keys=tx.message.account_keys
        assert keys[call.program_id_index]==spl and [keys[i] for i in call.accounts]==roles and call.data==data
    reset()
    tx,got=send([instruction(25)],[payer,operator])
    assert not isinstance(got,FailedTransactionMetadata),str(got)
    check_receipt(tx,got,[src,mint,dst,operator.pubkey()],pack("<BQB",12,25,6))
    assert vm.get_account(src).data==token_data(operator.pubkey(),55)
    assert vm.get_account(dst).data==token_data(payer.pubkey(),45)
    for ixs in ([instruction(101)],[instruction(25,5)],[instruction(25),instruction(101)]):
        reset()
        tx,got=send(ixs,[payer,operator])
        assert isinstance(got,FailedTransactionMetadata),str(got)
        assert vm.get_account(src)==before_src and vm.get_account(dst)==before_dst
    print("Transfer fixture: exact receipt, balances, two rejections and late transaction rollback.")
    pid2=Pubkey.new_unique();vm.add_program(pid2,init_image)
    uninit=Pubkey.new_unique()
    original=Account(10**7,bytes(165),spl)
    def init():
        return Instruction(pid2,b"\x00",[AccountMeta(uninit,False,True),AccountMeta(mint,False,False),
                           AccountMeta(operator.pubkey(),False,False),AccountMeta(spl,False,False)])
    vm.set_account(uninit,original)
    tx,got=send([init()],[payer])
    assert not isinstance(got,FailedTransactionMetadata),str(got)
    check_receipt(tx,got,[uninit,mint],b"\x12"+bytes(operator.pubkey()))
    assert vm.get_account(uninit).data==token_data(operator.pubkey(),0)
    vm.set_account(uninit,original);vm.set_account(mint,Account(10**7,bytes(82),spl))
    tx,got=send([init()],[payer])
    assert isinstance(got,FailedTransactionMetadata),str(got)
    assert vm.get_account(uninit)==original
    print("Initialization fixture: exact receipt, resulting account bytes and failed-mint rollback.")
    # Replay actual source positions in a separate minimal invocation ELF,
    # including destination-key-as-owner (not an independently supplied key).
    pid3=Pubkey.new_unique();vm.add_program(pid3,positional_image)
    filler0,filler1=Pubkey.new_unique(),Pubkey.new_unique()
    vm.set_account(filler0,Account(10**7,b"",Pubkey.default()))
    vm.set_account(filler1,Account(10**7,b"",Pubkey.default()))
    vm.set_account(uninit,original);vm.set_account(mint,Account(10**7,mint_data,spl))
    ix=Instruction(pid3,b"\x00",[AccountMeta(filler0,False,False),AccountMeta(filler1,False,False),
                   AccountMeta(mint,False,False),AccountMeta(uninit,False,True),AccountMeta(spl,False,False)])
    tx,got=send([ix],[payer])
    assert not isinstance(got,FailedTransactionMetadata),str(got)
    check_receipt(tx,got,[uninit,mint],b"\x12"+bytes(uninit))
    assert vm.get_account(uninit).data==token_data(uninit,0)
    print("Position-derived Init CPI fixture: actual ordered roles, owner key and state matched.")

if __name__=="__main__":
    exercise(Path(sys.argv[1]),Path(sys.argv[2]).resolve(),"449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a")
