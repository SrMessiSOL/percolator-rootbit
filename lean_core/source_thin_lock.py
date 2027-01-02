"""Conditional selector 12 source lemmas for Proofs/ThinLock and Audit/CloseThin.

Run after source_walk_close.py on the same project. We reuse the checked
threshold arithmetic and interpret the generated decision. The admission,
settlement and StaysWithout branches are cut points, not reachability claims.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from backing_invariants import BPS, SCALE, MAX, prove, require, words
from source_walk import sat
from source_walk_close import Fragment, LEAN, PINS, threshold


def margin_bounds(lines):
    # On the pinned walk this proves calc17=min(fee,move), the downward
    # rounding of contractsUp*mark, then the downward rounding of the fee.
    threshold(lines)
    step, fee, bps, curve, extra = z.Ints("step fee bps curve extra")
    # Relax divUp(12*step^2,10000) and divUp(fee*swing,10000) to arbitrary
    # nonnegative terms. This includes all CoversFiveMoves markets.
    rate = Fragment(lines[702:712], {14:fee, 15:step})
    covers = z.And(words(step,fee,bps), curve>=0, extra>=0,
                   5*step + curve + fee + extra <= bps)
    prove("12 CoversFiveMoves bounds the emitted rate", covers,
          z.And(rate.ok, 5*rate[17]<=bps, rate[17]<=fee))
    product = z.Int("contracts_up_times_mark")
    prove("12 downward position value never exceeds the margin base",
          z.And(product>=0, product<=MAX**2),
          product/SCALE <= (product+SCALE-1)/SCALE)

    # The real inequality also holds on naturals. In the linear step below
    # small is floor(value)*rate and big is ceil(value)*mmBps.
    lo, hi, r, m = z.Reals("lo hi rate mm_bps")
    small, big, required, minimum, locked = z.Ints("small big required minimum locked")
    for factor in (1,5):
        prove(f"12 products ordered by {factor}", z.And(0<=lo,lo<=hi,0<=r,factor*r<=m),
              factor*lo*r <= hi*m, "QF_NRA")
        # For nonzero rawBasis, marginNeeded is at least the minimum
        # and at least the rounded-up margin before any cushion.
        limit = small/BPS
        margins = z.And(small>=0, factor*small<=big, minimum>0,
                        required>=minimum, required>=(big+BPS-1)/BPS)
        thin = z.Or(locked==0, locked<limit)
        prove(f"12 threshold times {factor} fits the required margin",
              margins, factor*limit<=required)
        prove(f"12 thin lock times {factor} is strictly below margin",
              z.And(margins,locked>=0,thin), factor*locked<required)
    sat("12 MUTATION REJECTED dropping the positive margin floor",
        small==0,big==0,required==0,minimum==0,locked==0,
        required>=(big+BPS-1)/BPS,thin,5*locked>=required)


def decision(lines):
    side, mark, now, last, age, unpaid, missing, lock, limit, mm = z.Ints(
        "side mark now last age unpaid missing lock limit mm")
    status = z.Int("status")
    inputs = {1:side,7:status,11:last,12:age,18:mark,159:unpaid,175:missing,
              182:lock,193:limit,"walk_slot":now}
    body = lines[1398:1466]
    actual = Fragment(body,inputs)
    valid = z.And(words(*inputs.values(),mm),status<=255,side<=255)
    prove("12 decision flag operands",valid,z.And(*actual.flags))
    active = z.And(valid,side!=0,status==0,mark>0,now<=last+age)
    # Carry the actual source decision into the successful settlement
    # branch proved in source_walk_close.operation: a directional row goes
    # on a missing payment or a thin decision when its market can stay.
    stays = z.Bool("stays_without")
    broke = missing>0
    spent = z.And(actual[212]==1,stays)
    gone = z.Or(broke,spent)
    protected = z.And(mm>0,5*limit<=mm,z.Implies(broke,lock==0))
    prove("12 directional close requires a lock below three fifths of margin",
          z.And(active,protected,gone),
          z.And(actual.ok,5*lock<3*mm,lock<mm))
    survives = z.Or(unpaid>0,z.And(lock>0,lock>=limit),z.Not(stays))
    prove("12 successful active young visit leaves no unprotected survivor",
          z.And(active,z.Not(gone)),z.And(actual.ok,missing==0,survives))
    # The exact five-move boundary for step 100, fee 40 and mm 555:
    # swing = 512, fee uplift = 3. 10,000 of value gives leastOf = 40.
    example = z.And(active,mark==10000,limit==40,mm==555,stays,
                    missing==0,unpaid==0,actual.ok)
    sat("12 WITNESS just below fee",example,lock==39,spent)
    sat("12 WITNESS exact fee retained",example,lock==40,z.Not(gone))
    sat("12 WITNESS retained with unpaid gain",active,lock==0,unpaid>0,
        missing==0,stays,actual.ok,z.Not(gone))
    sat("12 WITNESS market would end",active,lock==0,unpaid==0,missing==0,
        z.Not(stays),actual.ok,z.Not(gone))
    # Suppressing the branch for a zero lock would leave a free position
    # whenever the two downward roundings produce a zero threshold.
    mutant = z.And(actual[212]==1,lock!=0,stays)
    sat("12 MUTATION REJECTED skipping a zero lock at a zero threshold",
        active,protected,limit==0,lock==0,unpaid==0,missing==0,actual.ok,
        spent,z.Not(mutant),z.Not(survives))


def portfolio():
    # Lift the local bound over every subset of the eight slots. Inactive
    # slots are zero terms. No free money remains after the close walk.
    locks = [z.Int(f"lock_{i}") for i in range(8)]
    margins = [z.Int(f"margin_{i}") for i in range(8)]
    lost = [z.Bool(f"goes_{i}") for i in range(8)]
    constraints = [z.And(0<=x,x<=m,z.Implies(g,x<m))
                   for x,m,g in zip(locks,margins,lost,strict=True)]
    full = z.Sum(locks)>=z.Sum(margins)
    prove("12 full aggregate paid coverage precludes a directional close",
          z.And(*constraints,full),z.Not(z.Or(*lost)))
    sat("12 MUTATION REJECTED allowing another lock above margin",
        *constraints[1:],full,locks[0]==2,margins[0]==1,
        locks[1]==0,margins[1]==1,lost[1])


def main(lean, project, out):
    require(subprocess.check_output(["git","-C",str(lean),"rev-parse","HEAD"],
                                    text=True).strip()==LEAN,"unexpected Lean revision")
    files = ["Proofs/ThinLock","Audit/CloseThin","Audit/Portfolio","Audit/Positions"]
    reviews = {name:sha256((lean/"Percolator/Core"/(name+".lean")).read_bytes()).hexdigest()
               for name in files}
    build = json.loads((project/"build.json").read_text())
    filename, pin = PINS[12]
    data = (project/filename).read_bytes()
    require(build["reference"]==LEAN and build["complete"] and build["manual"]==[]
            and 12 in build["generated"] and len(build["generated"])==24
            and sha256(data).hexdigest()==pin==build["bindings"]["12"]["source"]
            and sha256((project/"program.elf").read_bytes()).hexdigest()==build["elf_sha256"],
            "unreviewed source or build")
    lines = [""]+[line.strip() for line in data.decode().splitlines()]
    margin_bounds(lines)
    decision(lines)
    portfolio()
    evidence = dict(reference=LEAN, reviewed=reviews, selector=12, source_sha256=pin,
                    compiler=build["compiler"], build_elf_sha256=build["elf_sha256"],
                    formal_equivalence=False, solver=z.get_version_string(),
                    scope="Conditional source and arithmetic lemmas for one successful visit",
                    claims=["ThinLock bounds", "active young survivor disjunction",
                            "eight-slot paid coverage with no free capital"],
                    assumptions=["Representable threshold and audited settlement on directional rows",
                                 "Nonzero raw basis, positive minimum margin, CoversFiveMoves",
                                 "Successful Goes and kept-lock semantics of source_walk_close",
                                 "Each lock capped at its margin, zero lock on a missing payment"],
                    excludes=["Existence of a successful call or a two-call NoFreeRide history",
                              "Reachability, full Headline, Lean refinement, emitted code and runtime"])
    out.write_text(json.dumps(evidence,indent=2)+"\n")


if __name__=="__main__":
    main(*map(Path,sys.argv[1:]))
