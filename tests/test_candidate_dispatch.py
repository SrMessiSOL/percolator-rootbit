"""Exercise every absent opcode as a signed message in two fresh banks."""
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from test_candidate_replay import LEAN, execute
from check import Account, AccountMeta, DEPOSIT, Instruction, Keypair, Pubkey


def main(program,reference):
    if not __debug__:
        raise SystemExit("assertions required")
    image,lean = program.read_bytes(),reference.read_bytes()
    build = json.loads((program.parent/"build.json").read_text())
    selectors = set(build["generated"])
    assert len(selectors)==24 and 27 in selectors and build["complete"] and not build["manual"]
    assert sha256(image).hexdigest()==build["elf_sha256"] and sha256(lean).hexdigest()==LEAN
    payer = Keypair.from_seed(bytes([71])*32)
    pid,source,dest = [Pubkey.from_bytes(bytes([i])*32) for i in range(72,75)]
    initial = {source:Account(DEPOSIT,b"PFLO"+bytes([1])+bytes(899),pid),
               dest:Account(DEPOSIT,b"abc",Pubkey.default())}
    accounts = [AccountMeta(k,False,True) for k in (source,dest)]
    def pair(data,metas):
        ix = Instruction(pid,data,metas)
        a,b = [execute(pid,elf,payer,initial,[ix]) for elf in (image,lean)]
        assert a==b,(data,a[0],b[0])
        return a
    # Non-vacuity: this exact loader input allows the listed public close.
    assert pair(bytes([27]),accounts)[0] is None
    missing = sorted(set(range(256))-selectors)
    cases = [b""] + [bytes([i]) for i in missing]
    for data in cases:
        status,_,_,_,logs,_ = pair(data,accounts)
        assert status is not None and status.index==0 and not logs,data
    # Additional shapes exercise a zero-arity scan, duplicates and tails.
    extra = 0
    for metas in ([],accounts+[accounts[0]]):
        for data in (b"",bytes([1,27]),bytes([255])+bytes(216)):
            status,_,_,_,logs,_ = pair(data,metas)
            assert status is not None and status.index==0 and not logs,data
            extra += 1
    result = dict(elf_sha256=build["elf_sha256"],reference_sha256=LEAN,absent=missing,
                  empty=True,additional_shapes=extra,positive_controls=1,formal_equivalence=False)
    (program.parent/"dispatcher-replay.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Signed dispatch comparison:",len(cases),"basic rejections,",extra,"extra shapes, 1 positive control")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
