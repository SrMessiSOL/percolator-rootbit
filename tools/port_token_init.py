"""Strict lowering of CreateTokenCall with a self-authorized PDA and marked registry."""
import json
import re
from kernel_cpi import TOKEN
from port_cli import clean, records, require
from port_records import full, identifier, marked


def declaration(source):
    module=re.findall(r"(?m)^namespace ([\w.]+)\s*$",source)
    require(len(module)==1,"ambiguous module")
    start=re.search(r"(?m)^accounts\b",source)
    require(start,"missing account group")
    for line in source[:start.start()].splitlines():
        require(not line.strip() or re.fullmatch(
            r"(?:import|namespace|open)\s+[\w. ()]+|set_option autoImplicit false",line.strip()),
            "unsupported declaration")
    body=" ".join(source[start.start():].split())
    g=full(
        r"accounts (?P<g>\w+) := (?P<roles>\w+(?:, \w+)*) "
        r"@\[inline\] def (?P<call>\w+) : CreateTokenCall \(Fin (?P=g)\.count\) where "
        r"address := \{ tag := (?P<tag>[\w.]+), seed1 := \.account (?P=g)\.(?P<base>\w+), account := (?P=g)\.(?P<pda>\w+) \} "
        r"payer := (?P=g)\.(?P<payer>\w+) system := (?P=g)\.(?P<sys>\w+) tokenProgram := (?P=g)\.(?P<tok>\w+) "
        r"mint := (?P=g)\.(?P<mint>\w+) authority := (?P=g)\.(?P=pda) "
        r"@\[inline\] def (?P<blank>\w+) : AccountSpec \(Fin (?P=g)\.count\) := "
        r"\{ writable := true, signer := true, owner := \.program, minSize := (?P<rec>[\w.]+)\.size, "
        r"exactSize := some (?P=rec)\.size, tag := some \(0, 0\), errTag := Err\.accountAlreadyInitialized \} "
        r"@\[inline\] def (?P<asset>\w+) : AccountSpec \(Fin (?P=g)\.count\) := "
        r"\{ owner := \.account (?P=g)\.(?P=tok), minSize := 82, exactSize := some 82 \} "
        r"structure (?P<snapshot>\w+) where (?P<len>\w+) : UInt64 (?P<flag>\w+) : UInt8 "
        r"(?P<scale>\w+) : UInt8 (?P<ready>\w+) : UInt8 (?P<freeze>\w+) : UInt32 (?P<quote>\w+) : Pubkey (?P<key>\w+) : Pubkey "
        r"@\[inline\] def (?P<init>\w+) \((?P<bump>\w+) : UInt8\) \((?P<v>\w+) : (?P=snapshot)\) : Writes := "
        r"(?P=rec)\.init \{ (?P<updates>[^{}]+) \} "
        r"@\[inline\] def (?P<handler>\w+) \((?P<sign>\w+) : PdaSigner \(Fin (?P=g)\.count\)\) \(\w+ : UInt64\) : "
        r"Handler 1 \(Fin (?P=g)\.count\) 2 (?P=snapshot) Unit where targets := fun _ => (?P=g)\.(?P=base) "
        r"specs := \[\((?P=g)\.(?P=base), (?P=blank)\), \((?P=g)\.(?P=payer), \{ writable := true, signer := true \}\), "
        r"\((?P=g)\.(?P=pda), \{ writable := true \}\), \((?P=g)\.(?P=mint), (?P=asset)\)\] "
        r"distinct := \[\] errAlias := Err\.invalidAccountData read := do "
        r"let (?P=len) ← Query\.ixLen let (?P=flag) ← argByteAt 1 let (?P=scale) ← byte (?P=g)\.(?P=mint) 44 "
        r"let (?P=ready) ← byte (?P=g)\.(?P=mint) 45 let (?P=freeze) ← tag (?P=g)\.(?P=mint) 46 "
        r"let (?P=quote) ← readKey (?P=g)\.(?P=mint) let (?P=key) ← readKey (?P=g)\.(?P=pda) "
        r"return \{ (?P=len), (?P=flag), (?P=scale), (?P=ready), (?P=freeze), (?P=quote), (?P=key) \} "
        r"compute := fun (?P<c>\w+) _ => do Scalar\.require \((?P=c)\.(?P=len) == 2\) Err\.invalidInstructionData "
        r"Scalar\.require \((?P=c)\.(?P=flag) <= 1\) Err\.invalidInstructionData "
        r"Scalar\.require \((?P=c)\.(?P=ready) == 1\) Err\.invalidAccountData "
        r"Scalar\.require \((?P=c)\.(?P=flag) != 0 \|\| (?P=c)\.(?P=freeze) == 0\) Err\.invalidAccountData "
        r"fields := fun _ (?P<fields>\w+) _ _ => (?P=init) (?P=sign)\.bump (?P=fields) "
        r"event := fun _ (?P<slot>\w+) _ => ⟨(?P<event>\d+), (?P=slot), 0, 0, 0⟩ end "+re.escape(module[0]),
        body,"self-authorized token initializer")
    require(len({g[k] for k in ("len","flag","scale","ready","freeze","quote","key")})==7,
            "duplicate snapshot field")
    return module[0],g


def creation_tag(handler,dispatcher,constants):
    source,program,cs=map(clean,(handler,dispatcher,constants))
    ns,g=declaration(source)
    def one(pattern):
        hits=list(re.finditer(pattern,program,re.M))
        require(len(hits)==1,"unsupported token dispatcher")
        return hits[0]
    parent=one(r"^namespace ([\w.]+)\s*$")[1]
    require(ns.startswith(parent+"."),"unrelated entry")
    prefix=re.escape(ns[len(parent)+1:])
    body=one(r"^def "+prefix+r"\.(\w+) \(input : Ptr\) : SolanaM Unit :=\s+unroll_entry "
             r"\(Handler\.createAccountEntry \(\.token "+re.escape(g["call"])+r"\) "+re.escape(g["handler"])+
             r" \(input := input\)\)\s*(?=^def )")[1]
    entry=one(r"^def "+prefix+r"\.(\w+) \(input : Ptr\) : SolanaM Unit :=\s+CheckedDispatch\.exactly "
              +re.escape(g["g"])+r"\.count "+re.escape(body)+r" \(input := input\)\s*(?=^def )")[1]
    one(r"^def program \(input : Ptr\) : SolanaM Unit :=\s*"
        r"unroll_entry \(dispatchRows rows Err\.invalidInstructionData input\)\s*(?=^def |^end )")
    opened=[parent]+[x for line in re.findall(r"^open ([\w. ]+)$",program,re.M) for x in line.split()]
    from port_project import rows
    matches=[k for k,row in rows(program,cs).items() if ns+"."+entry==row["entry"] or
             any(ns+"."+entry==p+"."+row["entry"] for p in opened)]
    require(matches==[int(g["event"])],"create entry and event disagree")
    return matches[0]


def lower_token(handler,record_source,constants,profile,dispatcher):
    tag=creation_tag(handler,dispatcher,constants)
    _,g=declaration(clean(handler))
    cs=clean(constants)
    names=g["roles"].split(", ")
    require(len(set(names))==6 and names==[g[k] for k in ("base","payer","mint","pda","tok","sys")],
            "token account group mismatch")
    alias=profile["roles"]
    require(alias.keys()==set(names) and len(set(alias.values()))==6,"invalid account aliases")
    base,payer,mint,pda,token,system=[identifier(alias[k]) for k in names]
    seed=re.findall(r"(?m)^def "+re.escape(g["tag"].split(".")[-1])+r"\s*:\s*UInt32\s*:=\s*(0x[0-9A-Fa-f]+|[0-9]+)\s*$",cs)
    require(len(seed)==1 and int(seed[0],0)<2**32,"expected one UInt32 seed literal")
    raw=int(seed[0],0).to_bytes(4,"little")
    require(all(32<=b<=126 for b in raw),"non-printable token tag")
    literal=json.dumps(raw.decode("ascii"))
    marker,_,fields,_=marked(records(clean(record_source)),g["rec"].split(".")[-1],cs)
    labels=profile["fields"]
    require(set(labels)=={k for k,_,_ in fields} and len(set(labels.values()))==len(fields),"invalid registry layout")
    layout=" ".join(identifier(labels[k])+":"+ty for k,ty,_ in fields)
    flag=identifier(profile["flag"])
    error=profile["errors"]
    require(all(type(v) is int and 0<=v<2**32 for v in error.values()),"invalid ABI error")
    values={g["bump"]:("u8",f"bump_of({pda})")}
    for k,ty,expr in (("flag","u8",flag),("scale","u8",mint+".decimals"),("ready","u8",mint+".ready"),
                      ("freeze","u32",mint+".freeze_tag"),("quote","pubkey",mint+".key"),("key","pubkey",pda+".key")):
        values[g["v"]+"."+g[k]]=(ty,expr)
    updates=[x.rstrip(",") for x in g["updates"].split(" ")]
    require(len(updates)==3*(len(fields)-1),"incomplete registry initialization")
    writes=[f"{base}.{labels['magic']} = {marker}"]
    for i,(key,ty,_) in enumerate(fields[1:]):
        name,assign,rhs=updates[3*i:3*i+3]
        require(name==key and assign==":=","unexpected registry field")
        if re.fullmatch(r"[0-9]+",rhs):
            require(ty in ("u8","u16","u32","u64") and int(rhs)<2**int(ty[1:]),"invalid field literal")
            expr=str(int(rhs))
        else:
            require(rhs in values and values[rhs][0]==ty,"invalid registry expression")
            expr=values[rhs][1]
        writes.append(f"{base}.{labels[key]} = {expr}")
    return "\n".join([
        "program "+identifier(profile["program"]),"checked integers",f"input tag:u8 {flag}:u8",
        f"account {base} mut signer owned {layout}",f"account {payer} mut signer",
        f"account {mint} mint_header:opaque44 decimals:u8 ready:u8 freeze_tag:u32 freeze_authority:pubkey",
        f"account {pda} mut",f'callee {token} "{TOKEN}"',f'callee {system} "11111111111111111111111111111111"',
        f"pda {pda} = [{literal}, {base}.key]",
        f"require {base}.{labels['magic']} == 0 else {error['used']}",
        f"require tag == {tag} else {error['instruction']}",f"require {flag} <= 1 else {error['instruction']}",
        f"require {mint}.ready == 1 else {error['account']}",f"if {flag} == 0",
        f"    require {mint}.freeze_tag == 0 else {error['account']}","end","let slot:u64 = clock_slot()",*writes,
        f"create_pda({payer}, {pda}, {system}, {token}, {mint}, {pda})",f"log64({tag}, slot, 0, 0, 0)","accept",""])
