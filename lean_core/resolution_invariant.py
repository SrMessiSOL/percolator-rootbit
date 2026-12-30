"""A model invariant composed with the exact Resolve ELF Effect theorem."""
from hashlib import sha256
from itertools import product
import json


def conservation(promise, linked_report, standalone_report):
    import z3 as z
    from rb.checks.promise_spec import parse, policy, expression, align
    from rb.checks.promise_linear import abstract_unsat
    raw=promise.read_bytes()
    digest=sha256(raw).hexdigest()
    for report in (linked_report,standalone_report):
        assert report["status"]=="proved" and report["claims"]["Effect"]=="proved"
        assert report["promise_sha256"]==digest
    _,(inputs,roles),rules=parse(raw)
    assert rules[0]=="clock success" and rules[-1].startswith("event ")
    env,fields={},set()
    def symbol(name,kind):
        bits=256 if kind=="pubkey" else int(kind[1:])
        value=z.BitVec(name,bits)
        env[name]=z.ZeroExt(64-bits,value) if bits<64 else value
    for name,(_,kind) in inputs[0].items():symbol(name,kind)
    for role,flags,layout,end,metadata,tail in roles:
        assert metadata is None and tail is None
        symbol(role+".key","pubkey")
        symbol(role+".lamports","u64")
        for name,(_,kind) in layout.items():
            if kind.startswith("opaque"):continue
            full=role+"."+name
            symbol(full,kind);fields.add(full)
    symbol("clock","u64")
    admission,defined,post=policy(rules[1:-1],env,fields)
    # Mathematical sum does not wrap at 64 bits.
    invariant="market.pool + market.insurance + market.buffer + market.rewards"
    def total(state):
        value,valid=expression(invariant,state)
        return value,valid
    before,bvalid=total(env)
    after_env=dict(env,**{k:v for k,(v,_) in post.items()})
    after,avalid=total(after_env)
    a,b=align(before,after)
    domain=z.And(admission,defined,bvalid,avalid,*(ok for _,ok in post.values()))
    # Proof partitions correspond to source-independent economic cases,
    # not the compiler's branch structure. Exhaust all truth assignments.
    splits=[env["market.gains"]==0,env["market.insurance_key"]==0,
            env["market.reward_key"]==0,env["market.buffer_key"]==0]
    count=0;linear=0
    for flags in product((False,True),repeat=len(splits)):
        goal=z.simplify(z.And(domain,*(p if yes else z.Not(p) for p,yes in zip(splits,flags)),a!=b))
        solver=z.SolverFor("QF_BV");solver.set(timeout=500);solver.add(goal)
        result=solver.check()
        if result==z.unknown:
            if abstract_unsat(goal):linear+=1;result=z.unsat
            else:
                solver.set(timeout=30000);result=solver.check()
        assert result==z.unsat,(flags,str(result),solver.reason_unknown())
        count+=1
    # Missing-credit negative model must demonstrably violate the same
    # invariant in a permitted case. No abstract SAT is evidence.
    wrong_env=dict(after_env,**{"market.rewards":env["market.rewards"]})
    wrong,wvalid=total(wrong_env);a,b=align(before,wrong)
    solver=z.SolverFor("QF_BV");solver.set(timeout=30000)
    solver.add(domain,wvalid,env["market.gains"]==0,env["market.pool"]==1,
               env["market.insurance_key"]==0,a!=b)
    assert solver.check()==z.sat,"missing-credit control did not produce a concrete counterexample"
    return dict(status="proved",invariant=invariant,partitions=count,abstract_unsat=linear,
                negative_control="sat",promise_sha256=digest,
                linked_elf_sha256=linked_report["elf_sha256"],standalone_elf_sha256=standalone_report["elf_sha256"],
                scope="One successful Resolve transition under full fixed ABI certificate assumptions. "
                      "Mathematical sum of four recorded market balances, not token custody or whole-protocol history.")
