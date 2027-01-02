"""Domain of the bounded Core loaders for the three sufficient directions.

Start with the decoded metas and data of LocalTxSetup (Distinct for 15).
Treat an inactive tail of the remaining-account buffer existentially.
Give an explicit completion of that buffer for every group length. Check
the six predicates on dispatch/resume against the same MatcherAnswers
reply used by the header and fill proofs. This is the typed loader model.
"""
import z3 as z
from rb.bounded_paths import read_bytes, MAX_DATA, WIDTH
from rb.language import SPL, SPL22, address
from backing_invariants import MAX, prove, require, words
from current_offer_state import same, roles

Z = z.IntVal
BASE = {"dex":80,"market":472,"context":144}


def fits(v,n):
    return z.And(v>=0,v<1<<(8*n))


def encoding():
    # Prove the bounded little-endian load equation at every scalar
    # width in these records. Opaque padding has no numeric domain.
    mem = z.Array("raw_account",z.IntSort(),z.IntSort())
    off = z.Int("byte_offset")
    for n in (1,2,4,8,32):
        digits = z.IntVector("digit",n)
        value = z.Sum([x*(1<<(8*j)) for j,x in enumerate(digits)])
        pre = z.And(*(z.And(x>=0,x<=255) for x in digits))
        prove("Core decoded word "+str(n),pre,fits(value,n))
        subst = [(x,z.Select(mem,off+j)%256) for j,x in enumerate(digits)]
        same(z.substitute(value,*subst),read_bytes(mem,off,n),"integer decoder")
    x = z.Int("raw_byte")
    prove("Modulo 256 gives a byte",z.BoolVal(True),fits(x%256,1))


def dispatch(t):
    # LocalTxSetup supplies the actual address, Accounts excludes the
    # two SPL dispatches and self dispatch, Accepts gives return zero.
    # Both runtime length views refer to the same non-resized answer.
    v = t.initial
    key = v["matcher_program.key"]
    call, = t.calls
    width = t.env["context.size"]
    preds = [
        v["ask.matcher"]==v["context.key"],
        v["context.owner"]==key,
        z.And(key!=t.program_id,key!=int.from_bytes(address(SPL),"little"),
              key!=int.from_bytes(address(SPL22),"little")),
        z.And(call["count"]>=0,call["count"]<=48),
        call["status"]==0,
        z.And(width==call["reported"],width>=144,width<=MAX_DATA)]
    checks = [p for p,k in zip(t.conditions,t.guard_kinds,strict=True) if k=="cpi"]
    for raw,actual in zip(preds,checks,strict=True):
        same(raw,actual,"actual owner dispatch or resume predicate")
    same(call["count"],t.env["offered"]*6,"request prefix")
    old,new,reported,count,rent = z.Ints("old_size new_size returned count rent")
    # As in current_answered, if a resize had occurred, omitting
    # the writer would also satisfy AfterCall. Its zero lamports
    # contradict the universal MatcherAnswers on that same reply.
    live = z.And(*(z.Implies(z.Implies(new==old,r==rent),r!=0)
                   for r in (rent,Z(0))))
    agrees = z.Or(reported==new,z.And(reported==old,new==old))
    prove("MatcherAnswers no resize and bounded dispatch",
          z.And(144<=old,old<=MAX_DATA,live,agrees,0<=count,count<=8),
          z.And(new>=144,new<=MAX_DATA,reported==new,0<=count*6,count*6<=48))
    return len(preds)


def verify(tag,t,source):
    encoding()
    v = t.initial
    # Match the *entire* setup sequence, including the padding beyond
    # the last market. Widths are derived from the typed ABI.
    expected = [fits(t.program_id,32),fits(t.wire_len,8),fits(t.slot,8),
                fits(t.length,8),t.length<=16,t.wire_len>=1]
    same(v["tag"],read_bytes(t.wire,Z(0),1),"opcode from the instruction")
    fixed = list(t.p.accounts)
    order = {11:["dex","bid","ask","buyer","seller"],
             15:["dex","loser","taker","owner"],
             23:["dex","bid","buyer","ask","matcher_program","context","instructions"]}
    require(fixed==order[tag] and t.group_size==16,"fixed accounts and ordered tail")
    signers = {11:{"buyer","seller"},15:{"owner"},23:{"buyer"}}[tag]
    writable = set(roles(tag))|({"context"} if tag==23 else set())
    require({k for k,a in t.p.accounts.items() if "signer" in a.flags}==signers and
            {k for k,a in t.p.accounts.items() if "mut" in a.flags}==writable,
            "account permissions")
    padding = 0
    for k in fixed+[f"market[{i}]" for i in range(16)]:
        name = k.split("[")[0]
        base = 136 if name in roles(tag) else BASE.get(name,0)
        size = v[k+".size"]
        owner = name in ("dex","market",*roles(tag))
        require(t.prefix[k]==base,"loaded prefix "+k)
        items = [(v[k+"."+field],n) for field,n in
                 (("key",32),("owner",32),("size",8),("lamports",8))]
        tests = [fits(x,n) for x,n in items]
        if owner:
            tests.append(v[k+".owner"]==t.program_id)
        if name=="instructions":
            pinned = address("Sysvar1nstructions1111111111111111111111111")
            tests.append(v[k+".key"]==int.from_bytes(pinned,"little"))
        tests.append(z.And(size>=base,size<=MAX_DATA))
        if name in ("dex","market"):
            tests.append(size==base)
        for field,(at,kind) in t.layout[k].items():
            if not kind.startswith("opaque"):
                x,n = v[k+"."+field],WIDTH[kind]
                require(0<=at and at+n<=base,"header field "+field)
                tests.append(fits(x,n))
                items.append((x,n))
        expected.extend(tests)
        if name=="market":
            # No account beyond the provided list is assumed to be
            # owned or even present. Complete unused projections with
            # blank 472-byte records owned by this arbitrary program.
            fill = [(x,Z(0)) for x,_ in items if not (z.eq(x,size) or
                    z.eq(x,v[k+".owner"]))]
            fill.extend([(size,Z(base)),(v[k+".owner"],t.program_id)])
            blank = z.simplify(z.substitute(z.And(*tests),*fill))
            same(blank,z.simplify(fits(t.program_id,32)),"inactive market completion")
            padding += 1
    keys = [v[k+".key"] for k in fixed]
    expected.append(z.Distinct(*keys))
    for i in range(16):
        key = v[f"market[{i}].key"]
        expected.append(z.Implies(i<t.length,z.And(*(key!=k for k in keys))))
        keys.append(key)
    for pos,(a,b) in enumerate(zip(expected,t.conditions[:t.setup],strict=True)):
        same(a,b,("unexpected setup guard",tag,pos))
    n,length = z.Ints("markets ix_bytes")
    stride = 8 if tag==15 else 18
    prove("Accounts instruction length and position prefix",
          z.And(0<=n,n<=16,length>=1+stride*n,length<=MAX),
          z.And(words(n,length),length>=1,136+8*96==904,904<=MAX_DATA))
    return dict(setup=len(expected),inactive_completions=padding,
                dispatch=dispatch(t) if tag==23 else 0)
