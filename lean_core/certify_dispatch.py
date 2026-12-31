"""OnlyListed on the actual compact-scan sBPF prefix, starting at PC zero.

Assume a valid contiguous Solana loader buffer, with the input base and
length field address representable. A full record occupies 10336 bytes plus
its data padded to eight bytes. A duplicate occupies eight bytes. The proof
never assumes a fixed number of distinct accounts, a particular permission,
or a particular instruction size. No theorem about listed calls is inferred.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"tools")]
from port_cli import clean, numeric_constant
from project_candidate import CANDIDATE


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def table(lean):
    audit = (lean/"Percolator/Core/Audit/Program.lean").read_bytes()
    spec = clean(audit.decode())
    match = re.search(r"def opcodes : List UInt8 :=\s*\[([^\]]+)\]",spec)
    check(match and "def OnlyListed : Prop" in spec, "unrecognized audit")
    constants = clean((lean/"Percolator/Layout.lean").read_text())
    names = [name.strip() for name in match[1].split(",")]
    check(all(re.fullmatch(r"IxOp\.\w+",name) for name in names), "bad audit list")
    tags = [numeric_constant(constants,name.split(".")[1]) for name in names]
    check(len(set(tags))==len(tags)==24 and all(0<=t<256 for t in tags), "bad opcodes")
    return sorted(tags), sha256(audit).hexdigest()


def scan_lemma():
    # Prefix checked below: r2 = n, r5 = n - i and r3 denotes the first
    # unconsumed record. The concrete buffer has exactly n serialized
    # records before the length field. The measure r5 drops on either arm.
    n, i, length, offset = z.BitVecs("n i length offset",64)
    flag = z.BitVec("flag",8)
    maximum = 10*1024*1024
    stride = maximum + 10336
    remaining = n-i
    invariant = z.And(z.ULE(n,255), z.ULT(i,n), z.ULE(length,maximum),
                      z.UGE(offset,8), z.ULE(offset,8+i*stride), offset & 7 == 0)
    full = flag == 255
    step = z.If(full,(length+10343) & -8,z.BitVecVal(8,64))
    wire = z.If(full,10336+8*z.UDiv(length+7,8),z.BitVecVal(8,64))
    updated = offset + step
    preserves = z.And(step==wire, z.UGT(updated,offset), updated & 7 == 0,
                      z.ULE(updated,8+(i+1)*stride), z.ULT(remaining-1,remaining),
                      remaining-1==n-(i+1), (remaining-1==0)==(i+1==n))
    s = z.SolverFor("QF_BV")
    s.set(timeout=12000)
    s.add(invariant)
    for arm in (full,z.Not(full)):
        check(s.check(arm)==z.sat, "unreachable scan arm")
    check(s.check(z.Not(preserves))==z.unsat, "scan step or termination not established")


def verify(code, tags):
    # (opcode, packed src:dst, signed branch/load offset, immediate).
    # Exact fall-through, jump offsets and load widths matter. Any change
    # to the accepted instruction language requires a fresh review.
    def exit_at(pc,high):
        check(code[pc:pc+3]==[(0x18,0,0,0),(0,0,0,high),(0x95,0,0,0)],
              f"expected rejecting 64-bit exit at {pc}")
    def jump(pc,op,reg,value):
        actual,r,off,imm = code[pc]
        check((actual,r,imm)==(op,reg,value) and off>0 and pc+1+off<len(code),
              f"unexpected branch at {pc}")
        return pc+1+off
    check(code[:2]==[(0xbf,0x13,0,0),(0x79,0x32,0,0)], "arity load")
    exit_at(jump(2,0x25,2,255),11)
    check(code[3:17]==[
        (0x07,3,0,8),(0xbf,0x25,0,0),(0x15,5,10,0),
        (0x71,0x34,0,0),(0x15,4,2,255),(0x07,3,0,8),(0x05,0,4,0),
        (0x79,0x34,80,0),(0x07,4,0,10343),(0x57,4,0,-8),(0x0f,0x43,0,0),
        (0x17,5,0,1),(0x55,5,-10,0),(0x79,0x35,0,0)
    ], "unrecognized account scanner")
    bad = jump(17,0x15,5,0)
    exit_at(bad,3)
    check(code[18]==(0x71,0x34,8,0), "selector load")
    # For any other byte every JNE is taken. Its target must be the next
    # audit comparison or the very same nonzero exit as empty input. No
    # handler, side effect or other load is reachable along this chain.
    pc = 19
    sites = []
    for tag in tags:
        sites.append(pc)
        pc = jump(pc,0x55,4,tag)
    check(pc==bad, "unknown opcode path escaped rejection")
    return sites,bad


def main(lean,project):
    import os
    sys.path.insert(0,str(Path(os.environ["ROOTBIT_HOME"]).resolve()))
    from rb.sbpf import elf
    tags,audit = table(lean)
    build = json.loads((project/"build.json").read_text())
    index = json.loads((project/"review-index.json").read_text())
    image = (project/"program.elf").read_bytes()
    digest = sha256(image).hexdigest()
    check(build["reference"]==index["reference"]==CANDIDATE and build["generated"]==tags
          and not build["manual"] and build["complete"] and set(map(int,index["rows"]))==set(tags)
          and build["elf_sha256"]==index["candidate_sha256"]==digest
          and image==elf(image[120:]), "image, reference or opcode list mismatch")
    code = list(struct.iter_unpack("<BBhi",image[120:]))
    sites,bad = verify(code,tags)
    scan_lemma()
    for pc,inst in [(8,(0x07,3,0,16)),(17,(0x15,5,1,0)),(sites[-1],(0x55,4,1,255)),
                    (bad+1,(0,0,0,0))]:
        mutant = code.copy()
        mutant[pc] = inst
        try:
            verify(mutant,tags)
        except ValueError:
            continue
        raise ValueError(f"dispatch mutation accepted at {pc}")
    result = dict(claim="OnlyListed",entry_pc=0,reference=CANDIDATE,compiler=build["compiler"],
                  elf_sha256=digest,audit_sha256=audit,selectors=tags,comparison_pcs=sites,
                  rejection_pc=bad,empty=True,absent_bytes=256-len(tags),mutants_rejected=4,
                  scope=__doc__,solver=z.get_version_string(),formal_equivalence=False)
    (project/"only-listed.json").write_text(json.dumps(result,indent=2)+"\n")
    print("OnlyListed: empty and",256-len(tags),"unknown first bytes reject at PC",bad,
          "on",len(image),"bytes",digest)


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
