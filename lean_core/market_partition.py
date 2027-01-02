"""Application proof for the original, full CreateMarket contract.

Use the pinned Rootbit ABI checker and executable symbolic VM unchanged.
The stock first-failed-admission strategy can exceed its visit budget when
a key check branches on four lanes. Partition only by the first nonzero
refund lane, including the no-such-lane case. No key or permission is
assumed valid. Every case starts at PC zero of the same image.
"""
from hashlib import sha256
from functools import reduce
from operator import add,mul
import z3 as z
from rb import ir
from rb.language import Program,check
from rb.compiler import compile_program
from rb.checks import promise_vm as vm
from rb.checks.promise_spec import parse,match_layout,policy,align,expression
from rb.checks.promises import PROFILE


def solver(kind="QF_BV"):
    s=z.SolverFor(kind)
    s.set(timeout=30000)
    return s


def normalize_products(goal):
    """Canonicalize the order of additions and multiplications modulo 2^n.

    The VM can place the rounded fee before the base amount. Z3's ordinary
    sort_sums setting leaves some bit-vector sums in opposite orders. Group
    only operators of a single width that are commutative and associative.
    """
    cache={}
    def visit(term):
        key=term.get_id()
        if key in cache:
            return cache[key]
        kind=term.decl().kind()
        if kind in (z.Z3_OP_BADD,z.Z3_OP_BMUL):
            work=[term]
            values=[]
            while work:
                current=work.pop()
                if current.decl().kind()==kind:
                    work.extend(current.children())
                else:
                    values.append(visit(current))
            values.sort(key=lambda x:x.get_id())
            value=reduce(add if kind==z.Z3_OP_BADD else mul,values)
        else:
            pairs=[]
            for child in term.children():
                result=visit(child)
                if not z.eq(child,result):
                    pairs.append((child,result))
            value=z.substitute(term,*pairs) if pairs else term
        cache[key]=value
        return value
    return z.simplify(visit(goal),local_ctx=True)


def prove_absent(goal,label):
    """Only UNSAT can discharge the obligation. Preserve the exact fallback."""
    goal=z.simplify(goal,split_concat_eq=True,local_ctx=True,som=True,sort_sums=True)
    if z.is_false(goal):
        return
    goal=normalize_products(goal)
    if z.is_false(goal):
        return
    # Abstract expensive shared quotients consistently. An unconstrained
    # output covers every actual quotient. Never use an abstract SAT result.
    pending=[goal]
    seen=set()
    substitutions=[]
    while pending:
        term=pending.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        if term.decl().kind() in (z.Z3_OP_BUDIV,z.Z3_OP_BUDIV_I) and z.is_bv_value(term.arg(1)) and term.arg(1).as_long()==10000:
            substitutions.append((term,z.FreshConst(term.sort())))
        else:
            pending.extend(term.children())
    if substitutions:
        s=solver()
        s.set(timeout=500)
        s.add(z.substitute(goal,*substitutions))
        if s.check()==z.unsat:
            return
    s=solver()
    s.add(goal)
    status=s.check()
    if status!=z.unsat:
        print("Unresolved obligation",label,goal.sexpr()[:12000],flush=True)
    check(status==z.unsat,label+" failed: "+str(status)+" "+s.reason_unknown())


def admission_bridge(lines,env,admission):
    """Prove the arithmetic rewrite, checking that its hypotheses are policy conjuncts."""
    step="(5 * move + (12 * move * move + 9999) // 10000)"
    original=f"({step} * (10000 + liq)) + liq * 10000 <= mm * 10000"
    required=["im <= 10000","mm <= im","liq <= mm","move >= 1","move <= 1500"]
    allow=[line[6:] for line in lines if line.startswith("allow ")]
    check(allow.count(original)==1 and all(p in allow for p in required),"unrecognized margin domain")
    move,liq,mm=[env[k] for k in ("move","liq","mm")]
    bounds=z.And(*(expression(p,env)[0] for p in required))
    prove_absent(z.And(bounds,z.Not(z.And(z.ULE(move,1500),z.ULE(liq,10000),z.ULE(mm,10000)))),
                 "margin operands")
    # Both forms use only addition, multiplication and division by a
    # positive constant. All subterms are nonnegative and monotone.
    # Evaluate at the established maxima to check every u64 intermediate.
    m=1500
    l=10000
    upper=5*m+(12*m*m+9999)//10000
    maxima=[12*m*m+9999,upper,upper*(10000+l)+l*10000,10000*10000,
            upper*l+9999,upper+l+(upper*l+9999)//10000]
    check(max(maxima)<2**64,"unsafe narrow arithmetic")
    # Algebraically expand step * (10000 + liq), then replace the shared
    # nonlinear product by an arbitrary integer. The following integer
    # theorem therefore applies to every actual product and step.
    a,b,c,p=z.Ints("step liq mm product")
    check(z.is_true(z.simplify(a*(10000+b)==10000*a+a*b,som=True)),"distributivity")
    lhs=10000*a+p+b*10000<=c*10000
    rhs=a+b+(p+9999)/10000<=c
    s=solver("QF_LIA")
    s.add(z.Xor(lhs,rhs))
    check(s.check()==z.unsat,"rounding identity")
    # Only the proved, exact conjunct changes. All other policy clauses
    # still refer directly to the original independent promise.
    old=expression(original,env)[0]
    check(sum(z.eq(c,old) for c in admission.children())==1,"margin not a top-level policy clause")
    # Simplify the small terms individually as well as at the goal. This
    # keeps shared factors visible across the independent and VM terms.
    def operands(x,y):
        # Canonicalize commutative operands in the same order used by
        # rb.branches.ordered. Only unsigned + and * use this rule.
        return sorted((z.simplify(x),z.simplify(y)),key=lambda v:v.get_id())
    def add(x,y):
        a,b=operands(x,y)
        return z.simplify(a+b)
    def mul(x,y):
        a,b=operands(x,y)
        return z.simplify(a*b)
    def rounded(x):
        return z.UDiv(add(x,z.BitVecVal(9999,64)),10000)
    square=mul(mul(z.BitVecVal(12,64),move),move)
    step64=add(mul(z.BitVecVal(5,64),move),rounded(square))
    charge=rounded(mul(liq,step64))
    replacement=z.ULE(add(add(step64,liq),charge),mm)
    return z.And(*(replacement if z.eq(c,old) else c for c in admission.children()))


def cases(key):
    check(key.size()==256,"expected complete refund key")
    prefix=z.BoolVal(True)
    out=[]
    for i in range(4):
        part=z.simplify(z.Extract(64*i+63,64*i,key))
        out.append(z.And(prefix,part!=0))
        prefix=z.And(prefix,part==0)
    out.append(prefix)
    prove_absent(z.Not(z.Or(*out)),"refund case coverage")
    return out


def certify_market(path,against=None,*,selector=None,back_edge_limit=32):
    check((selector,against is not None) in ((2,True),(None,False)),"unsupported proof image")
    raw=path.read_bytes()
    file,layout,rules=parse(raw)
    check(rules[0]=="clock success" and rules[-1].startswith("event "),"expected clock and event")
    source=(path.parent/file).read_bytes()
    blob=ir.encode_typed(source.decode("utf8"),native_loops=selector is None)[0]
    program=Program(blob)
    metadata,views,tails,words=match_layout(program,layout)
    check(metadata=={"mint":82,"oracle":0} and not views and not tails and list(words.values())==[128],
          "unexpected market layout")
    image=against.read_bytes() if against is not None else compile_program(blob,**PROFILE)[0]
    code,mem,env,fields,permissions=vm.entry(program,image,context=True,metadata_sizes=metadata,word_views=words)
    if selector is not None:
        sites=[loc for loc,v in mem.items() if loc[0]==1 and loc[2]==1 and z.eq(v,env["tag"])]
        check(program.inputs["tag"]==(0,"u8") and len(sites)==1 and sites[0] not in fields,"selector ABI")
        env["tag"]=mem[sites[0]]=vm.word(selector)
    check("clock" not in env,"clock collision")
    env["clock"]=z.FreshConst(z.BitVecSort(64))
    lines=rules[1:-1]
    admission,defined,updated=policy(lines,env,set(fields.values()),word_views=words)
    prove_absent(z.Not(defined),"admission defined")
    predicates=[*admission_bridge(lines,env,admission).children(),*permissions.values()]
    eligible=z.And(*predicates)
    prove_absent(z.And(eligible,z.Not(z.And(*(valid for _,valid in updated.values())))),"post-state defined")
    # Non-vacuity is a SAT obligation on the original unmodified policy.
    witness=solver()
    witness.add(admission,*permissions.values(),env["move"]==1,env["liq"]==0)
    check(witness.check()==z.sat,"no concrete eligible input")
    event=[expression(x.strip(),env) for x in rules[-1][6:].split(";")]
    check(len(event)==5 and all(z.is_bv(x) for x,_ in event),"event arity")
    mutable={loc for loc,name in fields.items() if "mut" in program.accounts[name.split(".")[0]].flags}
    locations={}
    for loc,name in fields.items():
        locations.setdefault(name,[]).append(loc)
    def field(state,key):
        cells=sorted(locations[key])
        return state[cells[0]] if len(cells)==1 else z.Concat(*(state[k] for k in reversed(cells)))
    def mismatch(actual,pair):
        expected,valid=pair
        left,right=align(actual,expected)
        return z.Or(z.Not(valid),left!=right)
    sizes=[]
    success_paths=0
    for i,initial in enumerate(cases(env["refund"])):
        exits=list(vm.execute(code,mem,fields,initial_guard=initial,writable_fields=mutable,
                              back_edge_limit=back_edge_limit,local_calls=selector is not None or bool(program.functions),
                              clock=env["clock"],observe_event=True,clear_regions=True))
        sizes.append(len(exits))
        print("CreateMarket",selector,"refund case",i,"PC0 exits",len(exits),flush=True)
        prove_absent(vm.guarded_goal(initial,z.Not(z.Or(*(guard for guard,_,_ in exits)))),
                     f"case {i} execution coverage")
        for j,(guard,status,state) in enumerate(exits):
            label=f"case {i} exit {j} "
            success=z.simplify(status==0)
            logs=state.get(vm.EVENT_KEY,())
            if not z.is_true(success):
                prove_absent(vm.guarded_goal(guard,z.And(z.Not(success),eligible)),label+"Works")
                if logs:
                    prove_absent(vm.guarded_goal(guard,z.Not(success)),label+"event on rejection")
            if z.is_false(success):
                continue
            success_paths+=1
            admitted=vm.guarded_goal(guard,success)
            # Each conjunct is mandatory on every successful exit. Keep
            # arithmetic and identity obligations separate for the solver.
            for index,predicate in enumerate(predicates):
                prove_absent(vm.guarded_goal(admitted,z.Not(predicate)),label+f"OnlyIf predicate {index}")
            bad=z.Or(*(mismatch(field(state,key),value) for key,value in updated.items()))
            prove_absent(vm.guarded_goal(admitted,bad),label+"Effect")
            bad_event=(z.Or(*(mismatch(actual,pair) for actual,pair in zip(logs[0],event,strict=True)))
                       if len(logs)==1 else z.BoolVal(True))
            prove_absent(vm.guarded_goal(admitted,bad_event),label+"Event")
    check(success_paths>0,"no success paths")
    return image,dict(status="proved",claims=dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved"),
                      checker="application refund-lane partitions over rb.checks.promise_vm.execute",
                      entry_pc=0,selected_input_byte=selector,proof_back_edge_limit=back_edge_limit,
                      image_kind="supplied_full_elf" if against else "standalone",
                      solver=z.get_version_string(),elf_sha256=sha256(image).hexdigest(),elf_bytes=len(image),
                      promise_sha256=sha256(raw).hexdigest(),source_sha256=sha256(source).hexdigest(),
                      exits=sum(sizes),refund_partition_exits=sizes,coverage="proved",
                      margin_rewrite="integer rounding identity and no-wrap bounds",
                      metadata_account_sizes=metadata,fixed_word_views=words,
                      scope="Exact fixed-size distinct loader records and input length, arbitrary permissions and fields, "
                            "all key lanes and all fixed-region words, successful clock, sufficient compute, valid VM. "
                            "One log64 on success and none on rejection. No exact errors, rollback, CPI or deployment.")
