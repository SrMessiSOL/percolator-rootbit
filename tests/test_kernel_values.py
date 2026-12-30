"""Exercise projection reduction on actual checked Lean imports."""
import json
from pathlib import Path
import subprocess
import sys
from copy import deepcopy

def main():
    directory=Path(sys.argv[1])
    port=Path(__file__).resolve().parents[1]
    sys.path.insert(0,str(port/"tools"))
    from kernel_values import KernelValues,bind_scalar_origins,emit_from_ssa
    def read(name):return json.loads((directory/name).read_text())
    fixture=read("fixture-kernel.json")
    side=read("fixture-kernel.json.constructors.json")
    lower=KernelValues(fixture,side)
    for row in fixture["rows"]:
        decl=lower.declarations[lower.node(row["entry"])["name"]]
        lam=lower.node(decl["body"])
        assert lam["kind"]=="lam"
        value=lower.resolve(lower.ref(lam["body"],("x",)),"u64",
                            {"x":{"kind":"input","result_type":lam["type"]}})
        assert value and value["value"]=="x" and value["projection_trace"],value
        print("Independent record projection",row["selector"],value)
    if len(sys.argv)==2:return

    compiler=Path(sys.argv[2]).resolve()
    sys.path.insert(0,str(compiler))
    assert subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()=="4b7d8c60bcc6a8b56e73245a1b83bfea3b73f582"
    from rb import ir
    from rb.compiler import compile_program
    from rb.semantics import analyze
    from kernel_cpi import TOKEN
    graph=read("core-kernel.json")
    side=read("core-kernel.json.constructors.json")
    cli=port/"tools/port_cli.py"
    subprocess.run([sys.executable,"-I",str(cli),"kernel-effects",str(directory/"core-kernel.json"),
                    "--constructors",str(directory/"core-kernel.json.constructors.json"),
                    "-o",str(directory/"scalar-origin-plan.json")],check=True)
    report=read("scalar-origin-plan.json")
    entries=report["entries"];assert len(entries)==23
    n=0; signed=0; projections=0; candidates=[]; signed_candidates=[]
    for e in entries:
        for contract in e["cpi_contracts"]:
            info=contract["scalar_origins"]
            assert info["status"]=="resolved", (e["selector"],info)
            n+=len(info["operands"])
            projections+=sum(bool(x["origin"]["projection_trace"]) for x in info["operands"])
            print("Actual CPI scalar producers",e["selector"],info)
            if not info["operands"]:continue
            variables={}
            declarations=[]
            for i,d in enumerate(info["operands"]):
                o=d["origin"]
                if o["kind"]=="literal":continue
                assert o["kind"]=="ssa"
                name=f"scalar{i}";variables[o["value"]]=(name,o["type"])
                declarations.append(name+":"+o["type"].lower().replace("uint","u"))
            stmt=emit_from_ssa(contract,{i:f"slot{i}" for i in range(7)},variables)
            if contract["signer_seeds"]:
                signed+=1
                assert stmt=='invoke(slot6, [write(slot5), read(slot4), write(slot3), sign_with(slot5, ["dvlt", slot0.key, explicit_bump(scalar3)])], [u8(12), u64(scalar0), u8(scalar1)])',stmt
                roles="""account slot0
account slot1
account slot2
account slot3 mut token
account slot4
account slot5 mut token"""
            else:
                assert stmt=="invoke(slot6, [write(slot3), read(slot4), write(slot5), sign(slot2)], [u8(12), u64(scalar0), u8(scalar1)])",stmt
                roles="""account slot0
account slot1
account slot2 signer
account slot3 mut
account slot4
account slot5 mut"""
            source="program origin_transfer\nchecked integers\ninput "+" ".join(declarations)+f"\n{roles}\ncallee slot6 \"{TOKEN}\"\n{stmt}\naccept\n"
            assert len(analyze(source).invocations)==1
            image=compile_program(ir.encode(source))[0]
            assert len(image)>120
            (signed_candidates if contract["signer_seeds"] else candidates).append(image)
            # A disappeared source value cannot be silently guessed.
            try:emit_from_ssa(contract,{i:f"slot{i}" for i in range(7)}, {})
            except ValueError as exc:assert "typed SSA" in str(exc)
            else:raise AssertionError("missing scalar producer accepted")
    assert (n,signed,projections,len(candidates),len(signed_candidates))==(22,4,18,3,4),(n,signed,projections,len(candidates),len(signed_candidates))
    # Missing metadata must not resolve projections merely from the name.
    incomplete=deepcopy(side);incomplete["constructors"]=[]
    row=deepcopy(next(e for e in entries if e["selector"]==6))
    bind_scalar_origins(graph,incomplete,row)
    assert row["cpi_contracts"][0]["scalar_origins"]["status"]=="unresolved"
    replay(candidates[0],TOKEN)
    replay_signed(signed_candidates[0],TOKEN)
    print("Resolved",n,"scalar operands,",projections,"record projections; seven positional transfer fixtures built including four signed forms. No whole-handler lowering claimed.")

def replay(image,token_id):
    from struct import pack
    from solders.account import Account
    from solders.instruction import AccountMeta,Instruction
    from solders.keypair import Keypair
    from solders.litesvm import LiteSVM
    from solders.pubkey import Pubkey
    from solders.transaction import Transaction
    from solders.transaction_metadata import FailedTransactionMetadata
    spl=Pubkey.from_string(token_id)
    vm=LiteSVM().with_transaction_history(0)
    payer,operator=Keypair(),Keypair()
    vm.airdrop(payer.pubkey(),10**9);vm.airdrop(operator.pubkey(),10**7)
    pid,mint,src,dst,f0,f1=[Pubkey.new_unique() for _ in range(6)]
    vm.add_program(pid,image)
    for f in (f0,f1):vm.set_account(f,Account(10**7,b"",Pubkey.default()))
    vm.set_account(mint,Account(10**7,bytes(36)+pack("<QBB",100,6,1)+bytes(36),spl))
    def token(owner,amount):
        return Account(10**7,bytes(mint)+bytes(owner)+pack("<Q",amount)+bytes(36)+b"\x01"+bytes(56),spl)
    original_src=token(operator.pubkey(),80);original_dst=token(payer.pubkey(),20)
    vm.set_account(src,original_src);vm.set_account(dst,original_dst)
    def instruction(n,dec=6):
        return Instruction(pid,pack("<QB",n,dec),[AccountMeta(f0,False,False),AccountMeta(f1,False,False),
            AccountMeta(operator.pubkey(),True,False),AccountMeta(src,False,True),AccountMeta(mint,False,False),
            AccountMeta(dst,False,True),AccountMeta(spl,False,False)])
    tx=Transaction.new_signed_with_payer([instruction(25)],payer.pubkey(),[payer,operator],vm.latest_blockhash())
    result=vm.send_transaction(tx)
    assert not isinstance(result,FailedTransactionMetadata),str(result)
    assert vm.get_account(src)==token(operator.pubkey(),55) and vm.get_account(dst)==token(payer.pubkey(),45)
    inner=[i for group in result.inner_instructions() for i in group]
    assert len(inner)==1 and inner[0].stack_height()==2
    call=inner[0].instruction();keys=tx.message.account_keys
    assert keys[call.program_id_index]==spl and [keys[i] for i in call.accounts]==[src,mint,dst,operator.pubkey()]
    assert call.data==pack("<BQB",12,25,6)
    for ixs in ([instruction(90)],[instruction(25,5)],[instruction(25),instruction(90)]):
        vm.set_account(src,original_src);vm.set_account(dst,original_dst)
        tx=Transaction.new_signed_with_payer(ixs,payer.pubkey(),[payer,operator],vm.latest_blockhash())
        assert isinstance(vm.send_transaction(tx),FailedTransactionMetadata)
        assert vm.get_account(src)==original_src and vm.get_account(dst)==original_dst
    print("Position+SSA transfer fixture: exact CPI receipt, balances, rejecting and rollback controls passed.")

def replay_signed(image,token_id):
    from struct import pack
    from solders.account import Account
    from solders.instruction import AccountMeta,Instruction
    from solders.keypair import Keypair
    from solders.litesvm import LiteSVM
    from solders.pubkey import Pubkey
    from solders.transaction import Transaction
    from solders.transaction_metadata import FailedTransactionMetadata
    spl=Pubkey.from_string(token_id)
    vm=LiteSVM().with_transaction_history(0)
    payer=Keypair();vm.airdrop(payer.pubkey(),10**9)
    pid,mint,dst,f0,f1,f2=[Pubkey.new_unique() for _ in range(6)]
    src,bump=Pubkey.find_program_address([b"dvlt",bytes(f0)],pid)
    vm.add_program(pid,image)
    for f in (f0,f1,f2):vm.set_account(f,Account(10**7,b"",Pubkey.default()))
    vm.set_account(mint,Account(10**7,bytes(36)+pack("<QBB",100,6,1)+bytes(36),spl))
    def token(owner,amount):
        return Account(10**7,bytes(mint)+bytes(owner)+pack("<Q",amount)+bytes(36)+b"\x01"+bytes(56),spl)
    original_src=token(src,80);original_dst=token(payer.pubkey(),20)
    vm.set_account(src,original_src);vm.set_account(dst,original_dst)
    def instruction(n,b=bump):
        return Instruction(pid,pack("<QBB",n,6,b),[AccountMeta(f0,False,False),AccountMeta(f1,False,False),
            AccountMeta(f2,False,False),AccountMeta(dst,False,True),AccountMeta(mint,False,False),
            AccountMeta(src,False,True),AccountMeta(spl,False,False)])
    tx=Transaction.new_signed_with_payer([instruction(25)],payer.pubkey(),[payer],vm.latest_blockhash())
    result=vm.send_transaction(tx)
    assert not isinstance(result,FailedTransactionMetadata),str(result)
    assert vm.get_account(src)==token(src,55) and vm.get_account(dst)==token(payer.pubkey(),45)
    inner=[i for group in result.inner_instructions() for i in group]
    assert len(inner)==1 and inner[0].stack_height()==2
    call=inner[0].instruction();keys=tx.message.account_keys
    assert keys[call.program_id_index]==spl and [keys[i] for i in call.accounts]==[src,mint,dst,src]
    assert call.data==pack("<BQB",12,25,6)
    for ixs in ([instruction(90)],[instruction(25,(bump+1)%256)],[instruction(25),instruction(90)]):
        vm.set_account(src,original_src);vm.set_account(dst,original_dst)
        tx=Transaction.new_signed_with_payer(ixs,payer.pubkey(),[payer],vm.latest_blockhash())
        assert isinstance(vm.send_transaction(tx),FailedTransactionMetadata),str(tx)
        assert vm.get_account(src)==original_src and vm.get_account(dst)==original_dst
    print("PDA positional fixture: derived signer, repeated ordered meta, exact state and rollback matched.")

if __name__=="__main__":main()
