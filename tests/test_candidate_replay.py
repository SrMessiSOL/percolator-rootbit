"""Run the same signed messages on both complete 24-operation programs."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from struct import pack_into
import sys

HERE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(HERE/"lean_core"))
import integrated as core
from check import Account,AccountMeta,DEPOSIT,FailedTransactionMetadata,Instruction,Keypair,LiteSVM,Pubkey,SLOT,Transaction
from liquidation_cases import liquidation_cases
from history_ledger import report as ledger_report

LEAN="4bb51399a2b554d185b2802cb9fbe683bf9bbc5d86d276ca96e814b7717ffdf8"


def execute(program,image,payer,initial,instructions):
    bank=LiteSVM()
    bank.warp_to_slot(SLOT)
    bank.add_program(program,image)
    bank.airdrop(payer.pubkey(),10**9)
    for key,record in initial.items():
        bank.set_account(key,record)
    before={k:bank.get_account(k) for k in initial}
    tx=Transaction.new_signed_with_payer(instructions,payer.pubkey(),[payer],bank.latest_blockhash())
    receipt=bank.send_transaction(tx)
    failed=isinstance(receipt,FailedTransactionMetadata)
    meta=receipt.meta() if failed else receipt
    status=receipt.err() if failed else None
    after={k:bank.get_account(k) for k in initial}
    assert not any(meta.inner_instructions()) and bank.get_balance(payer.pubkey())==10**9-meta.fee()
    if failed:
        assert after==before
    return status,after,meta.fee(),meta.return_data(),[s for s in meta.logs() if s.startswith("Program log:")],bytes(tx)


def close_probes(pid,image,lean,payer):
    # Use an unrelated rent recipient. Neither payload account signs.
    source,beneficiary,owner=[Pubkey.new_unique() for _ in range(3)]
    cases=[("open",4,0),("unknown",4,2),("wrong magic",3,0)]
    cases.extend(("balance",off,1) for off in (104,112,120,128))
    cases.extend(("high balance byte",off+7,128) for off in (104,112,120,128))
    cases.extend(("occupied",136+i*96,1) for i in range(8))
    cases.extend(("high byte",off,1) for off in (5,6,7))
    cases.extend((kind,4,1) for kind in ("ready","readonly","extra byte","alias","wrong owner",
                                        "readonly record","wrong size","oversized","missing","trailing","rollback"))
    cases.extend(("data recipient",size,1) for size in (3,128))
    failures=[]
    accepted=0
    for kind,off,value in cases:
        data=bytearray(904)
        pack_into("<4sI",data,0,b"PFLO",1)
        data[40:72]=bytes(owner)
        recipient=Account(DEPOSIT,b"",Pubkey.default())
        if kind=="data recipient":
            recipient=Account(DEPOSIT+1,bytes(range(1,off+1)),Pubkey.new_unique())
        else:
            data[off]=value
        if kind=="wrong size":
            data.pop()
        if kind=="oversized":
            data.append(0)
        initial={source:Account(DEPOSIT,bytes(data),owner if kind=="wrong owner" else pid),
                 beneficiary:recipient}
        accounts=[AccountMeta(source,False,kind!="readonly record"),
                  AccountMeta(source if kind=="alias" else beneficiary,False,kind!="readonly")]
        if kind=="missing":
            accounts.pop()
        if kind=="trailing":
            accounts.append(AccountMeta(owner,False,False))
        call=Instruction(pid,bytes([27])+bytes(int(kind=="extra byte")),accounts)
        calls=[call,call] if kind=="rollback" else [call]
        got,ref=[execute(pid,b,payer,initial,calls) for b in (image,lean)]
        if got!=ref:
            failures.append((kind,off,str(got[0]),str(ref[0]),got[4],ref[4]))
        status,after,_,_,logs,_=ref
        assert (status is None)==(kind in ("ready","data recipient")),(kind,off,status)
        if kind=="alias":
            from check import TransactionErrorInstructionError, InstructionErrorCustom
            assert status==TransactionErrorInstructionError(0,InstructionErrorCustom(1))
        if kind=="rollback":
            assert status.index==1
        if status is None or kind=="rollback":
            assert logs==[f"Program log: 0x1b, {SLOT:#x}, 0x0, 0x0, 0x0"]
        if status is None:
            accepted+=1
            assert after[source] is None
            assert after[beneficiary]==Account(recipient.lamports+DEPOSIT,recipient.data,recipient.owner,
                                              recipient.executable,recipient.rent_epoch)
    print("Public close comparison,",accepted,"full refunds and",len(cases)-accepted,
          "rejections, differences",failures,flush=True)
    return failures


def main(folder,reference):
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    lean=reference.read_bytes()
    assert len(lean)==260200 and sha256(lean).hexdigest()==LEAN
    data=json.loads((folder/"build.json").read_text())
    image=(folder/"program.elf").read_bytes()
    assert data["complete"] is True and data["manual"]==[] and not data["formal_equivalence"]
    assert set(data["generated"])==core.SELECTORS|{27} and sha256(image).hexdigest()==data["elf_sha256"]
    payer=Keypair.from_seed(bytes([49])*32)
    dex,market,pfl,owner,other,pid=[Pubkey.new_unique() for _ in range(6)]
    failures=close_probes(pid,image,lean,payer)
    # The new liquidation rule can change outcomes compared with 521fd3c.
    # Preserve the old input distribution and use the pinned candidate ELF
    # as the new oracle for errors, terminal bytes and events.
    counts=Counter()
    mismatches=[]
    for name,calls,_,initial in liquidation_cases(dex,market,pfl,owner,other,pid,DEPOSIT,SLOT):
        assert all(not c.signed for c in calls)
        instructions=[Instruction(pid,c.data,[AccountMeta(k,False,k in c.writable) for k in c.keys]) for c in calls]
        observed,expected=[execute(pid,b,payer,initial,instructions) for b in (image,lean)]
        counts["commit" if expected[0] is None else "rollback"]+=1
        if expected[0] is None and expected[1][pfl].data[4:8]==bytes([1,0,0,0]):
            # Let liquidation earn eligibility, then collect in the same
            # transaction. Retrying after retirement must roll back both.
            beneficiary=Pubkey.new_unique()
            snapshot={**initial,beneficiary:Account(DEPOSIT,b"",Pubkey.default())}
            close=Instruction(pid,bytes([27]),[AccountMeta(pfl,False,True),AccountMeta(beneficiary,False,True)])
            for n in (1,2):
                rows=[execute(pid,b,payer,snapshot,instructions+[close]*n) for b in (image,lean)]
                if rows[0]!=rows[1]:
                    mismatches.append((name,n,str(rows[0][0]),str(rows[1][0])))
                error,after=rows[1][:2]
                if n==1 and error is None:
                    assert after[pfl] is None and after[beneficiary].lamports==2*DEPOSIT
                    counts["earned"]+=1
                if n==2:
                    assert error is not None
                    if error.index==len(instructions)+1:
                        counts["late rollback"]+=1
        if observed!=expected:
            mismatches.append((name,str(observed[0]),str(expected[0]),
                               [k for k in initial if observed[1][k]!=expected[1][k]]))
    assert min(counts["commit"],counts["rollback"])>0
    print("Candidate liquidation histories",counts,"differences",mismatches,flush=True)
    receipts,covered=core.economic_path(image,lean,budget_checks=True)
    assert covered==core.SELECTORS and len(receipts)==86
    print("All 23 shared operations passed the candidate continuous history",flush=True)
    costs=[]
    audit_steps=[]
    public,all_covered=core.economic_path(image,lean,public_exit=True,costs=costs,audit_steps=audit_steps)
    assert all_covered==core.SELECTORS|{27} and len(public)==87
    assert len(costs)==len(public) and all(size<=1232 for _,_,size,*_ in costs)
    assert [(name,r,l) for name,_,_,r,l,_ in costs]==public
    def totals(rows):
        return dict(transactions=len(rows),rootbit_cu=sum(x[3] for x in rows),
                    lean_cu=sum(x[4] for x in rows))
    summary=dict(all=totals(costs),commits=totals([x for x in costs if not x[1]]),
                 rollbacks=totals([x for x in costs if x[1]]))
    assert summary["commits"]["transactions"]==82 and summary["rollbacks"]["transactions"]==5
    print("Continuous public-exit history CU",json.dumps(summary),flush=True)
    (folder/"history-costs.json").write_text(json.dumps(dict(
        reference_sha256=LEAN,elf_sha256=data["elf_sha256"],elf_bytes=len(image),lean_bytes=len(lean),
        summary=summary,transactions=[dict(index=i,name=name,rollback=failed,wire_bytes=size,
            rootbit_cu=r,lean_cu=l) for i,(name,failed,size,r,l,_) in enumerate(costs,1)]
    ),indent=2)+"\n")
    print("All 24 operations passed a continuous history including public exit and late rollback",flush=True)
    assert counts["earned"]==counts["late rollback"]>0
    assert not (failures or mismatches),(failures,mismatches)
    assert [(s["name"],s["rollback"]) for s in audit_steps]==[(n,f) for n,f,*_ in costs]
    ledger=ledger_report(audit_steps,data,LEAN)
    (folder/"ledger-history.json").write_text(json.dumps(ledger,indent=2)+"\n",encoding="utf8")
    (folder/"differential.json").write_text(json.dumps(dict(
        reference_sha256=LEAN,elf_sha256=data["elf_sha256"],liquidations=counts,
        shared_history=len(receipts),public_exit_history=len(public),histories_overlap=True,
        selectors=sorted(all_covered),formal_equivalence=False
    ),indent=2)+"\n")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
