"""Exercise projection reduction on actual checked Lean imports."""
import json
from pathlib import Path
import subprocess
import sys
from copy import deepcopy

BASELINE="449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a"

def exercise(directory,compiler=None,pin=BASELINE,count=23):
    port=Path(__file__).resolve().parents[1]
    sys.path.insert(0,str(port/"tools"))
    from kernel_values import KernelValues,bind_scalar_origins,emit_from_ssa,scalar_leaves,emit_from_loads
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
    if compiler is None:return

    sys.path.insert(0,str(compiler))
    assert subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()==pin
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
    entries=report["entries"];assert len(entries)==count
    all_contracts=[(e["selector"],c) for e in entries for c in e["cpi_contracts"]]
    assert len(all_contracts)==8
    for tag,c in all_contracts:
        info=c["scalar_origins"]
        assert info["status"]=="resolved",(tag,info)
        print("Actual CPI scalar producers",tag,info,flush=True)
    resolved=sum(len(c["scalar_origins"]["operands"]) for _,c in all_contracts)
    projected=sum(bool(x["origin"]["projection_trace"]) for _,c in all_contracts for x in c["scalar_origins"]["operands"])
    assert (resolved,projected)==(22,18),(resolved,projected)
    print("All scalar producer origins resolved",resolved,projected,flush=True)
    n=0; signed=0; projections=0; candidates=[]; signed_candidates=[]; choices=[]
    physical=[]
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
            conditional=False
            for d in info["operands"]:
                origin=d["origin"]
                if origin["kind"]=="select-eq":
                    choices.append((e["selector"],d["section"],d["operand"]))
                    conditional=True
                    asked,zero,held,fallback=scalar_leaves(origin)
                    assert asked==fallback and asked["value"]!=held["value"]
                    assert asked["producer"]==held["producer"]=="LeanSVM.loadU64"
                    assert zero["kind"]=="literal" and zero["value"]==0
                    assert origin["projection_trace"] and not info["machine_certified"]
                for o in scalar_leaves(origin):
                    if o["kind"]=="literal":continue
                    assert o["kind"]=="ssa"
                    if o["value"] in variables:continue
                    if contract["signer_seeds"] and d["section"]=="signer_seeds" and d["operand"]==2:
                        # Explicit fixture storage binding, not inferred Core layout.
                        # The CLI must not claim the source load itself is emitted.
                        variables[o["value"]]=("slot0.bump",o["type"])
                    else:
                        name=f"scalar{len(declarations)}";variables[o["value"]]=(name,o["type"])
                        declarations.append(name+":"+o["type"].lower().replace("uint","u"))
            stmt=emit_from_ssa(contract,{i:f"slot{i}" for i in range(7)},variables)
            if contract["signer_seeds"]:
                signed+=1
                expected='invoke(slot6, [write(slot5), read(slot4), write(slot3), sign_with(slot5, ["dvlt", slot0.key, explicit_bump(slot0.bump)])], [u8(12), u64(scalar0), u8(scalar1)])'
                if conditional:
                    assert declarations==["scalar0:u64","scalar1:u64","scalar2:u8"]
                    expected=("var port_choice0:u64 = scalar0\nif scalar0 == 0\n    port_choice0 = scalar1\nend\n"
                              +expected.replace("scalar0","port_choice0").replace("scalar1","scalar2"))
                    missing=dict(variables)
                    del missing[held["value"]]
                    try:emit_from_ssa(contract,{i:f"slot{i}" for i in range(7)},missing)
                    except ValueError as exc:assert "typed SSA" in str(exc)
                    else:raise AssertionError("missing conditional producer accepted")
                assert stmt==expected,stmt
                roles="""account slot0 owned bump:u8
account slot1
account slot2
account slot3 mut
account slot4
account slot5 mut"""
                bare=dict(variables)
                bump_entry=next(d for d in info["operands"] if d["section"]=="signer_seeds" and d["operand"]==2)
                bare[bump_entry["origin"]["value"]]=("input_bump","UInt8")
                try:emit_from_ssa(contract,{i:f"slot{i}" for i in range(7)},bare)
                except ValueError as exc:assert "account field binding" in str(exc)
                else:raise AssertionError("bare input bump accepted")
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
            if contract["signer_seeds"]:signed_candidates.append((image,conditional))
            else:candidates.append(image)
            # The operand coordinates must be recovered from the actual loads,
            # including the instruction cursor after all trailing accounts.
            fields,loaded=emit_from_loads(contract,{i:f"slot{i}" for i in range(7)})
            pda=bool(contract["signer_seeds"])
            expected={None:"ix0:u8 ix1:u64",0:"gap0:opaque4 at4:u8 at5:u8" if pda else "gap0:opaque5 at5:u8"}
            if conditional:expected[1]="gap0:opaque400 at400:u64"
            assert fields==expected,(e["selector"],fields)
            assert "u8(slot0.at5)" in loaded
            if pda:assert "explicit_bump(slot0.at4)" in loaded
            if conditional:assert "if ix1 == 0\n    port_choice0 = slot1.at400" in loaded
            else:assert "u64(ix1)" in loaded
            layout=roles.splitlines()
            for index in fields:
                if index is not None:layout[index]=f"account slot{index} owned "+fields[index]
            fragment="\n".join(["program loaded_transfer","checked integers","input "+fields[None],
                                *layout,f'callee slot6 "{TOKEN}"',loaded,"accept",""])
            assert len(analyze(fragment).invocations)==1
            physical.append((compile_program(ir.encode(fragment))[0],pda,conditional,e["selector"]))
            # A disappeared source value cannot be silently guessed.
            try:emit_from_ssa(contract,{i:f"slot{i}" for i in range(7)}, {})
            except ValueError as exc:assert "typed SSA" in str(exc)
            else:raise AssertionError("missing scalar producer accepted")
    assert (n,signed,projections,len(candidates),len(signed_candidates))==(22,4,18,3,4),(n,signed,projections,len(candidates),len(signed_candidates))
    assert choices==[(21,"payload",1)],choices
    assert len(physical)==7
    for name in ("LeanSVM.Input.skipAccounts","LeanSVM.AccountView.dataPtr","instSubUInt64","instAddUInt64"):
        altered=dict(graph,nodes=[dict(n,name="Other."+name) if
                     n.get("kind")=="const" and n.get("name")==name else n for n in graph["nodes"]])
        # Alter the stored effect for skipAccounts as well since this test
        # deliberately uses the existing plan rather than re-running extraction.
        row=deepcopy(next(e for e in entries if e["selector"]==21))
        for step in row["steps"]:
            if step.get("callee")==name:step["callee"]="Other."+name
        bind_scalar_origins(altered,side,row)
        c=row["cpi_contracts"][0]
        assert c["scalar_origins"]["status"]=="resolved" and c["scalar_loads"]["status"]=="unresolved"
        try:emit_from_loads(c,{i:f"slot{i}" for i in range(7)})
        except ValueError as exc:assert "unresolved scalar loads" in str(exc)
        else:raise AssertionError("missing physical address accepted")
    # Equally shaped terms using a different equality or decision instance
    # must not be translated as ordinary integer equality.
    for name in ("instLinearOrderPackageUInt64","instDecidableEqBool"):
        altered=dict(graph,nodes=[dict(n,name="Other."+name) if
                     n.get("kind")=="const" and n.get("name")==name else n for n in graph["nodes"]])
        row=deepcopy(next(e for e in entries if e["selector"]==21))
        bind_scalar_origins(altered,side,row)
        info=row["cpi_contracts"][0]["scalar_origins"]
        assert info["status"]=="unresolved" and info["operands"][0]["origin"] is None
    # Missing metadata must not resolve projections merely from the name.
    incomplete=deepcopy(side);incomplete["constructors"]=[]
    row=deepcopy(next(e for e in entries if e["selector"]==6))
    bind_scalar_origins(graph,incomplete,row)
    assert row["cpi_contracts"][0]["scalar_origins"]["status"]=="unresolved"
    for image in candidates:replay(image,TOKEN)
    for image,conditional in signed_candidates:replay_signed(image,TOKEN,conditional)
    for image,pda,conditional,tag in physical:
        if pda:replay_signed(image,TOKEN,conditional,tag)
        else:replay(image,TOKEN,tag)
    print("Seven additional physical load fragments matched SPL receipts. Source control flow and effects remain separate.")
    print("Resolved",n,"scalar operands,",projections,"record projections; seven positional transfer fixtures built including four signed forms. No whole-handler lowering claimed.")

def instruction_failure(result,ixs):
    """Account contents can change between identical messages. Reject pre-execution failures."""
    from solders.transaction_metadata import FailedTransactionMetadata
    from solders.transaction_status import TransactionErrorInstructionError
    assert isinstance(result,FailedTransactionMetadata),str(result)
    error=result.err()
    assert isinstance(error,TransactionErrorInstructionError) and error.index==len(ixs)-1,str(error)


def replay(image,token_id,tag=None):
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
    def precision(d):return Account(10**7,bytes([17,18,19,20,21,d]),pid)
    if tag is not None:vm.set_account(f0,precision(6))
    vm.set_account(mint,Account(10**7,bytes(36)+pack("<QBB",100,6,1)+bytes(36),spl))
    def token(owner,amount):
        return Account(10**7,bytes(mint)+bytes(owner)+pack("<Q",amount)+bytes(36)+b"\x01"+bytes(56),spl)
    original_src=token(operator.pubkey(),80);original_dst=token(payer.pubkey(),20)
    vm.set_account(src,original_src);vm.set_account(dst,original_dst)
    def instruction(n,dec=6):
        data=pack("<QB",n,dec) if tag is None else pack("<BQ",tag,n)
        return Instruction(pid,data,[AccountMeta(f0,False,False),AccountMeta(f1,False,False),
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
    for dec,ixs in ((6,[instruction(90)]),(5,[instruction(25,5)]),(6,[instruction(25),instruction(90)])):
        if tag is not None:vm.set_account(f0,precision(dec))
        vm.set_account(src,original_src);vm.set_account(dst,original_dst)
        tx=Transaction.new_signed_with_payer(ixs,payer.pubkey(),[payer,operator],vm.latest_blockhash())
        instruction_failure(vm.send_transaction(tx),ixs)
        assert vm.get_account(src)==original_src and vm.get_account(dst)==original_dst
    print("Position+SSA transfer fixture: exact CPI receipt, balances, rejecting and rollback controls passed.")

def replay_signed(image,token_id,conditional=False,tag=None):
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
    for f in (f1,f2):vm.set_account(f,Account(10**7,b"",Pubkey.default()))
    def bump_record(b):return Account(10**7,bytes([b]) if tag is None else bytes([17,18,19,20,b,6]),pid)
    def balance_record(held):return Account(10**7,b"\x55"*400+pack("<Q",held),pid)
    vm.set_account(f0,bump_record(bump))
    if conditional and tag is not None:vm.set_account(f1,balance_record(37))
    vm.set_account(mint,Account(10**7,bytes(36)+pack("<QBB",100,6,1)+bytes(36),spl))
    def token(owner,amount):
        return Account(10**7,bytes(mint)+bytes(owner)+pack("<Q",amount)+bytes(36)+b"\x01"+bytes(56),spl)
    original_src=token(src,80);original_dst=token(payer.pubkey(),20)
    vm.set_account(src,original_src);vm.set_account(dst,original_dst)
    def instruction(n,held=37):
        data=pack("<QQB",n,held,6) if conditional else pack("<QB",n,6)
        if tag is not None:data=pack("<BQ",tag,n)
        return Instruction(pid,data,[AccountMeta(f0,False,False),AccountMeta(f1,False,False),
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
    assert vm.get_account(f0)==bump_record(bump)
    failures=[(bump,[instruction(90)],37),((bump+1)%256,[instruction(25)],37),(bump,[instruction(25),instruction(90)],37)]
    if conditional:
        vm.set_account(src,original_src);vm.set_account(dst,original_dst)
        tx=Transaction.new_signed_with_payer([instruction(0,37)],payer.pubkey(),[payer],vm.latest_blockhash())
        result=vm.send_transaction(tx)
        assert not isinstance(result,FailedTransactionMetadata),str(result)
        assert vm.get_account(src)==token(src,43) and vm.get_account(dst)==token(payer.pubkey(),57)
        inner=[i for group in result.inner_instructions() for i in group]
        assert len(inner)==1 and inner[0].stack_height()==2
        call=inner[0].instruction();keys=tx.message.account_keys
        assert keys[call.program_id_index]==spl and [keys[i] for i in call.accounts]==[src,mint,dst,src]
        assert call.data==pack("<BQB",12,37,6) and vm.get_account(f0)==bump_record(bump)
        failures.extend([(bump,[instruction(0,90)],90),(bump,[instruction(25),instruction(0,70)],70)])
    for b,ixs,held in failures:
        if conditional and tag is not None:vm.set_account(f1,balance_record(held))
        vm.set_account(f0,bump_record(b));vm.set_account(src,original_src);vm.set_account(dst,original_dst)
        tx=Transaction.new_signed_with_payer(ixs,payer.pubkey(),[payer],vm.latest_blockhash())
        instruction_failure(vm.send_transaction(tx),ixs)
        assert vm.get_account(src)==original_src and vm.get_account(dst)==original_dst and vm.get_account(f0)==bump_record(b)
        if conditional and tag is not None:assert vm.get_account(f1)==balance_record(held)
    print("PDA positional fixture: derived signer, repeated ordered meta, exact state and rollback matched.")


def fixture_cpi(compiler,pin=BASELINE):
    """Generic typed-storage test without waiting for upstream Lean elaboration."""
    compiler=Path(compiler).resolve()
    sys.path[:0]=[str(compiler),str(Path(__file__).resolve().parents[1]/"tools")]
    assert subprocess.check_output(["git","-C",str(compiler),"rev-parse","HEAD"],text=True).strip()==pin
    from kernel_values import emit_from_ssa
    from kernel_cpi import SIGNED,TOKEN
    from rb import ir
    from rb.compiler import compile_program
    from rb.semantics import analyze
    def pos(i):return {"account_index":i}
    def item(kind,ref):return {"kind":kind,"ref":ref}
    payload=[{"kind":"u8","literal":12},item("u64","amount"),item("u8","precision")]
    seeds=[item("u32_le","tag"),item("key_ptr_32","key"),item("u8","bump")]
    origins=[dict(section="payload",operand=i,origin={"kind":"ssa","value":n,"type":t})
             for i,n,t in ((1,"a","UInt64"),(2,"d","UInt8"))]
    origins += [dict(section="signer_seeds",operand=0,origin={"kind":"literal","value":1953265252,"type":"UInt32"}),
                dict(section="signer_seeds",operand=2,origin={"kind":"ssa","value":"b","type":"UInt8"})]
    contract=dict(source_call=SIGNED,metas=[dict(writable=w,signer=s) for w,s in
                  ((True,"none"),(False,"none"),(True,"none"),(False,"pda"))],
                  payload=payload,signer_seeds=seeds,
                  account_origins=dict(status="conditional",program=pos(6),metas=list(map(pos,(5,4,3,5))),
                      repeated_meta_roles=[{"role":3,"same_as":0}],
                      key_pointers=[dict(section="signer_seeds",operand=1,origin=pos(0))]),
                  scalar_origins=dict(status="resolved",operands=origins))
    roles={i:f"slot{i}" for i in range(7)}
    variables={"a":("amount","UInt64"),"d":("decimals","UInt8"),"b":("slot0.bump","UInt8")}
    statement=emit_from_ssa(contract,roles,variables)
    source=f"""program generic_signed_transfer
checked integers
input amount:u64 decimals:u8
account slot0 owned bump:u8
account slot1
account slot2
account slot3 mut
account slot4
account slot5 mut
callee slot6 "{TOKEN}"
{statement}
accept
"""
    assert len(analyze(source).invocations)==1
    image=compile_program(ir.encode(source))[0]
    replay_signed(image,TOKEN)
    for invalid in ("bump","missing.bump","slot0.key"):
        binding=dict(variables,b=(invalid,"UInt8"))
        try:
            stmt=emit_from_ssa(contract,roles,binding)
            analyze(source.replace(statement,stmt))
        except ValueError:pass
        else:raise AssertionError("invalid storage binding accepted: "+invalid)
    print("Independent signed-storage binding, exact receipt, wrong bump and rollback passed.")

if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1]=="--fixture-cpi":fixture_cpi(sys.argv[2])
    else:exercise(Path(sys.argv[1]),Path(sys.argv[2]).resolve() if len(sys.argv)>2 else None)
