"""Straight-line scalar redistribution with exact, disjoint unsigned balances.

Split the helper on its Boolean inputs and one zero test. In each partition
an amount is the set of original balances that contribute to it. Subtraction
needs subset containment. Checked additions must be disjoint and fit within
one eventual output, so reassociation preserves success and failure. The
backend only supports whole transfers to stationary destinations.
"""
from itertools import product
import re

from port_cli import WIDTH, clean, dispatch_target, records, require
from port_records import full, identifier, marked, number


def distinct(names):
    require(len(set(names))==len(names),"ambiguous local")


def stripped(source,start):
    marker=re.search(r"(?m)^"+start+r"\b",source)
    require(marker is not None,"missing "+start)
    for line in source[:marker.start()].splitlines():
        require(not line.strip() or re.fullmatch(
            r"(?:import|namespace|open)\s+[\w. ()]+|set_option autoImplicit false",line.strip()),
            "unknown preamble")
    return source[marker.start():]


def transfer_matrix(support):
    """Evaluate a restricted, checked Scalar helper for all Boolean partitions."""
    source=clean(support)
    signature=full(
        r"structure (?P<shape>\w+) where\s+\((?P<out>[\w ]+) : UInt64\)\s+"
        r"@\[inline\] def (?P<name>\w+) \((?P<amounts>[\w ]+) : UInt64\) \((?P<flags>[\w\s]+) : Bool\) :\s*"
        r"Scalar (?P=shape) := do\s+(?P<body>[\s\S]+?)\s+return ⟨(?P<results>[^⟩]+)⟩\s+end [\w.]+",
        stripped(source,"structure").strip(),"scalar flow helper")
    amounts=signature["amounts"].split()
    flags=signature["flags"].split()
    outputs=signature["out"].split()
    distinct(amounts+flags);distinct(outputs)
    require(len(outputs)==len(amounts)-1 and 2<=len(outputs)<=16 and 1<=len(flags)<=6,"unsupported flow shape")
    indices=set(range(len(outputs)))
    table={}
    for done,*bits in product([False,True],repeat=len(flags)+1):
        totals={name:{i} for i,name in enumerate(amounts[1:])}
        totals["0"]=set()
        gates=dict(zip(flags,bits))
        additions=[]
        def pred(cond):
            result=True
            for arg in cond.split(" && "):
                key=arg.removeprefix("!")
                require(key in gates,"unresolved condition")
                result &= gates[key] != arg.startswith("!")
            return result
        def expr(text):
            if text.startswith("(") and text.endswith(")"):text=text[1:-1]
            parts=text.split(" - ")
            require(len(parts) in (1,2) and all(x in totals for x in parts),"unresolved scalar")
            result=totals[parts[0]]
            if len(parts)==2:
                sub=totals[parts[1]]
                require(sub<=result,"unproven subtraction")
                result=result-sub
            return result
        for line in signature["body"].splitlines():
            if not line.strip():continue
            m=re.fullmatch(r"let ([A-Za-z_][\w']*) (:=|←) (.+)",line.strip())
            require(m is not None,"unknown helper operation")
            name,op,rhs=m.groups()
            require(name not in gates and name not in totals and name!=amounts[0],"shadowed local")
            if op=="←":
                add=re.fullmatch(r"Scalar\.add (\([\w']+ - [\w']+\)|[\w']+) (\([\w']+ - [\w']+\)|[\w']+)",rhs)
                require(add is not None,"expected checked addition")
                left,right=map(expr,add.groups())
                require(left.isdisjoint(right),"balance counted twice")
                totals[name]=left|right
                additions.append(totals[name])
            elif rhs==amounts[0]+" == 0":
                gates[name]=done
            else:
                choice=re.fullmatch(r"if (.*?) then ([\w']+) else ([\w']+)",rhs)
                require(choice is not None,"expected pure selection")
                yes,no=expr(choice[2]),expr(choice[3])
                totals[name]=yes if pred(choice[1]) else no
        result=[expr(t.strip()) for t in signature["results"].split(",")]
        require(len(result)==len(indices) and set.union(*result)==indices and sum(map(len,result))==len(indices),
                "flow is not a partition of source balances")
        require(all(any(s<=out for out in result) for s in additions),"unpreserved overflow")
        require(all(not out or i in out for i,out in enumerate(result)),"nonstationary destination")
        owners={origin:i for i,out in enumerate(result) for origin in out}
        if done:table[tuple(bits)]=owners
        else:require(all(k==v for k,v in owners.items()),"flow can change while active")
    return signature["name"],signature["shape"],outputs,table


def schedule(table,tests,balances,role,overflow):
    """Factor common code before and after each binary choice."""
    drains=[i for i in range(len(balances)) if all(row[i]!=i for row in table.values())]
    require(len(drains)==1,"expected one unconditional drain")
    drain=drains[0]
    recipients={row[drain] for row in table.values()}
    order=sorted(range(len(balances)),key=lambda i:(i not in recipients,i))
    def moves(mapping):
        steps=[]
        for src in order:
            dst=mapping[src]
            if src==dst:continue
            steps.append((dst,src))
            if src!=drain:steps.append((None,src))
        return steps
    def emit(items,indent):
        lines=[]
        for dst,src in items:
            a=balances[src] if src!=drain else role+"."+balances[src]
            if dst is None:
                lines.append(f"{indent}{a} = 0")
            else:
                b=balances[dst]
                lines.extend([f"{indent}require {a} <= 18446744073709551615 - {b} else {overflow}",
                              f"{indent}{b} = {b} + {a}"])
        return lines
    def tree(rows,level,indent):
        paths=list(rows.values())
        if all(x==paths[0] for x in paths):return emit(paths[0],indent)
        require(level<len(tests),"missing choice")
        prefix=[];suffix=[]
        while all(paths) and all(x[0]==paths[0][0] for x in paths):
            prefix.append(paths[0][0])
            for path in paths:path.pop(0)
        while all(paths) and all(x[-1]==paths[0][-1] for x in paths):
            suffix.insert(0,paths[0][-1])
            for path in paths:path.pop()
        halves=[{bits[1:]:row for bits,row in rows.items() if bits[0]==value} for value in (False,True)]
        if halves[0]==halves[1]:
            body=tree(halves[0],level+1,indent)
        else:
            def score(group):
                return min((dest for path in group.values() for dest,_ in path if dest is not None),default=len(balances))
            first=int(score(halves[1])<=score(halves[0]))
            at,invert=tests[level]
            yes,no=[tree(halves[i],level+1,indent+"    ") for i in (first,1-first)]
            require(yes,"empty positive arm")
            body=[f"{indent}if is_zero({role}, {at}, 32) == {first ^ int(invert)}",*yes]
            if no:body.extend([indent+"else",*no])
            body.append(indent+"end")
        return emit(prefix,indent)+body+emit(suffix,indent)
    locals_=[balances[i] for i in order if i!=drain]
    return [*(f"    var {k}:u64 = {role}.{k}" for k in locals_),
            *tree({b:moves(row) for b,row in table.items()},0,"    "),
            f"    {role}.{balances[drain]} = 0",*(f"    {role}.{k} = {k}" for k in balances if k!=balances[drain])]


def lower_flow(handler,record_source,constants,profile,dispatcher,support):
    src,wrapper,tag=dispatch_target(handler,dispatcher,constants)
    cs=clean(constants)
    helper,result,outputs,table=transfer_matrix(support)
    body=" ".join(stripped(src,"accounts").split())
    g=full(
        r"accounts (?P<group>\w+) := (?P<target>\w+) structure (?P<seen>\w+) where "
        r"\((?P<preserved>\w+) : UInt8\) \((?P<high>\w+) : UInt16\) \((?P<words>[\w ]+) : UInt64\) \((?P<keys>[\w ]+) : Bool\) "
        r"open (?P=group) in @\[inline\] def (?P<entry>\w+) \(_ : UInt64\) : Handler 1 \(Fin (?P=group)\.count\) 1 (?P=seen) (?P<result>\w+) where "
        r"targets := fun _ => (?P=target) specs := \[\((?P=target), (?P<record>[\w.]+)\.account \{ writable := true \}\)\] "
        r"errAlias := (?P<alias>[\w.]+) read := do check \(\(← ixLen\) == 1\) Err\.invalidInstructionData "
        r"check \(\(← (?P=record)\.q\.(?P<state>\w+) (?P=target)\) == (?P<before>[\w.]+)\) (?P<state_error>[\w.]+) "
        r"check \((?P<zero>.*?)\) (?P<zero_error>[\w.]+) let (?P<first>\w+) ← word (?P=target) 0 "
        r"return ⟨← (?P=record)\.q\.(?P<saved>\w+) (?P=target), \((?P=first) >>> 48\)\.toUInt16, (?P<reads>[^⟩]+)⟩ "
        r"compute := fun (?P<v>\w+) (?P<now>\w+) => do Scalar\.require \((?P=v)\.(?P<since>\w+) < (?P=now)\) (?P<late>[\w.]+) "
        r"(?P<helper>\w+) (?P<args>.*?) fields := fun _ (?P<s>\w+) _ (?P<h>\w+) => (?P=record)\.set "
        r"\[\.header (?P<after>[\w.]+) (?P=s)\.(?P=preserved) (?P=s)\.(?P=high), \.(?P<clear>\w+) 0, "
        r"\.(?P<num>\w+) \(if (?P=s)\.(?P<left>\w+) < (?P=s)\.(?P<right>\w+) then (?P=s)\.(?P=left) else (?P=s)\.(?P=right)\), "
        r"\.(?P<den>\w+) (?P=s)\.(?P=right), (?P<writes>[^\]]+)\] "
        r"event := fun (?P<ev>\w+) (?P<slot>\w+) _ => ⟨(?P<tag>\d+), (?P=slot), (?P=ev)\.(?P=right), 0, 0⟩",
        body,"scalar flow handler")
    err=profile["errors"]
    require(all(type(v) is int and 0<=v<2**32 for v in err.values()),"invalid ABI errors")
    require(g["entry"]==wrapper[3] and number(cs,wrapper[4])==err["entry"] and number(cs,g["alias"])==err["alias"],
            "flow entry differs")
    require(g["helper"]==helper and g["result"]==result and int(g["tag"])==tag,"missing flow binding")
    magic,bad,fields,size=marked(records(clean(record_source)),g["record"].split(".")[-1],cs)
    def at(key,typ):
        hits=[o for k,t,o in fields if k==key and t==typ]
        require(len(hits)==1,"missing or mistyped "+key)
        return hits[0]
    require(at(g["state"],"u8")==4 and at(g["saved"],"u8")==5 and any(t=="u16" and o==6 for _,t,o in fields),
            "unsupported header projection")
    words,keys=g["words"].split(),g["keys"].split()
    distinct([g["preserved"],g["high"],*words,*keys])
    def query(text,typ):
        prefix=r"← keyIsZero \(" if typ=="pubkey" else "← "
        suffix=r"\)" if typ=="pubkey" else ""
        match=re.fullmatch(prefix+re.escape(g["record"])+r"\.q\.(\w+) "+re.escape(g["target"])+suffix,text)
        require(match,"unrecognized read")
        at(match[1],typ)
        return match[1]
    reads=g["reads"].split(", ")
    require(len(reads)==len(words)+len(keys),"snapshot arity")
    seen={k:query(text,"u64" if k in words else "pubkey") for k,text in zip(words+keys,reads)}
    require(g["since"] in words and g["left"] in words and g["right"] in words,"invalid word use")
    empty=[]
    for expr in g["zero"].split(" && "):
        require(expr.startswith("(") and expr.endswith(") == 0"),"unexpected check")
        empty.append(query(expr[1:-6],"u64"))
    args=g["args"].split()
    nflags=len(next(iter(table)))
    require(len(args)==len(outputs)+1+nflags,"wrong helper arity")
    params=[]
    for expr in args[:-nflags]:
        m=re.fullmatch(re.escape(g["v"])+r"\.(\w+)",expr)
        require(m and m[1] in words,"unsupported flow amount")
        params.append(m[1])
    require(params[0]==g["right"],"active-case mismatch")
    tests=[]
    for expr in args[-nflags:]:
        inverted=expr.startswith("(!") and expr.endswith(")")
        m=re.fullmatch(re.escape(g["v"])+r"\.(\w+)",expr[2:-1] if inverted else expr)
        require(m and m[1] in keys,"unsupported key predicate")
        tests.append((at(seen[m[1]],"pubkey"),inverted))
    affected=[seen[k] for k in params[1:]]
    distinct([*affected,seen[params[0]],g["clear"],g["num"],g["den"]])
    require(seen[g["left"]] in affected,"unverified ratio input")
    for name in ("clear","num","den"):at(g[name],"u64")
    require(g["writes"]==", ".join(f".{k} {g['h']}.{v}" for k,v in zip(affected,outputs)),
            "flow writes must match sources")
    labels=profile["fields"];gaps=profile["gaps"]
    require(set(labels)=={g["state"],*empty,*[seen[k] for k in words+keys],g["clear"],g["num"],g["den"]},
            "ABI labels differ from fields")
    require(set(gaps).isdisjoint(labels) and set(gaps)<={k for k,_,_ in fields} and "magic" not in gaps,
            "invalid gap bindings")
    distinct(["magic",*labels.values(),*gaps.values()])
    layout=[]
    bounds=[(k,t,o) for k,t,o in fields if k=="magic" or k in labels or k in gaps]
    for i,(key,kind,off) in enumerate(bounds):
        width=(bounds[i+1][2] if i+1<len(bounds) else size)-off
        if key in gaps:
            layout.append(identifier(gaps[key])+":opaque"+str(width))
        else:
            require(width==WIDTH[kind],"unmapped ABI bytes")
            layout.append(identifier(labels.get(key,key))+":"+("opaque32" if kind=="pubkey" else kind))
    role=identifier(profile["role"])
    def path(k):return role+"."+labels[k]
    def const(k):return number(cs,g[k])
    trigger=labels[seen[g["right"]]]
    numerator=labels[g["num"]]
    limit=path(seen[g["left"]])
    flow=schedule(table,tests,[labels[k] for k in affected],role,err["overflow"])
    return "\n".join([
        "program "+identifier(profile["program"]),"checked integers","input tag:u8",
        f"account {role} mut owned "+" ".join(layout),f"require tag == {tag} else {err['instruction']}",
        f"require {role}.lamports != 0 else {err['rent']}",f"require {role}.magic == {magic} else {bad}",
        f"require {path(g['state'])} == {const('before')} else {const('state_error')}",
        *(f"require {path(key)} == 0 else {const('zero_error')}" for key in empty),
        "let now:u64 = clock_slot()",f"require {path(seen[g['since']])} < now else {const('late')}",
        f"let {trigger}:u64 = {role}.{trigger}",f"var {numerator}:u64 = {trigger}",
        f"if {limit} < {trigger}",f"    {numerator} = {limit}","end",f"if {trigger} == 0",*flow,"end",
        f"{path(g['state'])} = {const('after')}",f"{path(g['clear'])} = 0",
        f"{path(g['num'])} = {numerator}",f"{path(g['den'])} = {trigger}",
        f"log64({tag}, now, {trigger}, 0, 0)","accept",""])
