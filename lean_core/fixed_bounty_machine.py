"""Prove a fixed-size two-account retirement from PC zero of a supplied ELF.

Use the verifier's existing sBPF semantics. Its standard fixed layout does
not model a writable metadata-only beneficiary. Here the ABI supplies that
account explicitly and makes each writable 64-bit cell canonical, so byte
reads and subsequent word stores or memset refer to the same storage.
"""
import struct
import z3 as z


class Words(dict):
    """One backing word per aligned account cell, with little-endian subreads."""
    def copy(self):
        return Words(self)

    def __contains__(self,loc):
        if dict.__contains__(self,loc):
            return True
        frame,at,width=loc
        return (frame==1 and width in (1,2,4) and at%8+width<=8
                and dict.__contains__(self,(1,at-at%8,8)))

    def __getitem__(self,loc):
        if dict.__contains__(self,loc):
            return dict.__getitem__(self,loc)
        if loc not in self:
            raise KeyError(loc)
        _,at,width=loc
        word=dict.__getitem__(self,(1,at-at%8,8))
        first=8*(at%8)
        return z.ZeroExt(64-8*width,z.Extract(first+8*width-1,first,word))


def check(ok,reason):
    if not ok:
        raise ValueError(reason)


def word(n):
    return z.BitVecVal(n,64)


def fresh(bits=64):
    return z.FreshConst(z.BitVecSort(bits))


def expected_absent(condition,label):
    solver=z.SolverFor("QF_BV")
    solver.set(timeout=12000)
    solver.add(z.simplify(condition))
    result=solver.check()
    check(result==z.unsat,f"{label} failed ({result})")


def prove(vm,image,*,selector,source_size,recipient_size,marker,signer_required,guards,back_edges=16):
    """Check all paths, including event shape and the failure write frame.

    guards(read, recipient_key) supplies ordered application conditions and
    rejection codes after the header checks. read(offset,width) projects the
    initial source data, and recipient_key is a tuple of four u64 words.
    The machine guards come solely from executing the linked instructions.
    """
    check(0<=selector<=255 and 0<source_size<=4096 and source_size%8==0,
          "expected an aligned fixed source")
    check(0<=recipient_size<=10*1024*1024,"invalid beneficiary length")
    check(image==vm.elf(image[120:]) and len(image)%8==0,"unexpected ELF envelope")
    code=list(struct.iter_unpack("<BBhi",image[120:]))
    mem=Words({(1,0,8):word(2)})
    pid=[fresh() for _ in range(4)]
    clock=fresh()
    source=8
    dest=source+10336+source_size
    wire=dest+10336+((recipient_size+7)&~7)
    ownership=[]
    for base,size in ((source,source_size),(dest,recipient_size)):
        signer,writable=fresh(1),fresh(1)
        # Full records, not duplicate references. Signers and writable bits
        # vary independently. All four key words are symbolic.
        mem[1,base,1]=word(255)
        mem[1,base+1,1]=z.ZeroExt(63,signer)
        mem[1,base+2,1]=z.ZeroExt(63,writable)
        for i,owner in enumerate(pid):
            mem[1,base+8+8*i,8]=fresh()
            mem[1,base+40+8*i,8]=fresh()
            if base==source:
                ownership.append(mem[1,base+40+8*i,8]==owner)
        mem[1,base+72,8]=fresh()
        mem[1,base+80,8]=word(size)
    for offset in range(0,source_size,8):
        mem[1,source+88+offset,8]=fresh()
    mem[1,wire,8]=word(1)
    mem[1,wire+8,1]=word(selector)
    for index,p in enumerate(pid):
        mem[1,wire+9+index*8,8]=p
    # No cells for recipient data or loader padding. Access to either fails
    # closed. The only writable recipient cell is its balance.
    clears={(1,source+offset,8) for offset in range(40,88+source_size,8)}
    debit=(1,source+72,8)
    credit=(1,dest+72,8)
    allowed=clears|{credit}
    def read(offset,width):
        check(0<=offset and width in (1,2,4,8) and offset+width<=source_size,
              "invalid expected source projection")
        check(offset%8+width<=8,"cross-word expected projection")
        original=mem[1,source+88+offset-offset%8,8]
        return z.LShR(original,8*(offset%8)) & word((1<<(8*width))-1)
    total=z.ZeroExt(1,mem[debit])+z.ZeroExt(1,mem[credit])
    # Exact first-error precedence of this fixed ABI, including the pair
    # of source header checks that precedes destination permissions.
    conditions=[(mem[1,source+2,1]==1,4<<32),(z.And(*ownership),18<<32),
                (mem[debit]!=0,16<<32),(read(0,4)==int.from_bytes(marker,"little"),100),
                (mem[1,dest+2,1]==1,4<<32)]
    if signer_required:
        conditions.append((mem[1,dest+1,1]==1,8<<32))
    conditions.extend(guards(read,tuple(mem[1,dest+8+8*i,8] for i in range(4))))
    conditions.append((z.Extract(64,64,total)==0,24<<32))
    eligible=z.And(*(p for p,_ in conditions))
    first_error=word(0)
    for predicate,reason in reversed(conditions):
        first_error=z.If(predicate,first_error,word(reason))
    solver=z.SolverFor("QF_BV")
    solver.set(timeout=12000)
    codes=sorted({reason for _,reason in conditions})
    for reason in [0,*codes]:
        check(solver.check(first_error==reason)==z.sat,f"unreachable expected status {reason}")
    exits=list(vm.execute(code,mem,allowed,writable_fields=allowed,back_edge_limit=back_edges,
                          local_calls=True,clock=clock,observe_event=True,clear_regions=True))
    check(exits,"no exits")
    expected_absent(z.Not(z.Or(*(g for g,_,_ in exits))),"path coverage")
    for i,(guard,status,state) in enumerate(exits):
        success=status==0
        expected_absent(z.And(guard,success,z.Not(eligible)),f"OnlyIf exit {i}")
        expected_absent(z.And(guard,eligible,z.Not(success)),f"Works exit {i}")
        expected_absent(z.And(guard,status!=first_error),f"first error exit {i}")
        changed=[]
        for cell in allowed:
            value=word(0) if cell in clears else z.Extract(63,0,total)
            changed.append(state[cell]!=z.If(success,value,mem[cell]))
        expected_absent(z.And(guard,z.Or(*changed)),f"Effect exit {i}")
        logs=state.get(vm.EVENT_KEY,())
        if len(logs)==1:
            wanted=(word(selector),clock,word(0),word(0),word(0))
            valid=z.And(success,*(a==b for a,b in zip(logs[0],wanted,strict=True)))
        else:
            valid=z.And(z.Not(success),len(logs)==0)
        expected_absent(z.And(guard,z.Not(valid)),f"Event exit {i}")
    return dict(status="proved",entry_pc=0,selected_input_byte=selector,
                image_kind="supplied_full_elf",source_size=source_size,recipient_size=recipient_size,
                proof_back_edge_limit=back_edges,exits=len(exits),coverage="proved",
                first_error="proved",reachable_errors=codes,
                solver=z.get_version_string(),claims=dict(OnlyIf="proved",Works="proved",Effect="proved",Event="proved"))
