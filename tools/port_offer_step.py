"""Compile the PerAnswer step for one pair of located OfferCall rows.

Both row bases are byte offsets within the table tail, in Reads taker/maker
order. The caller must check the accounts, locate or reserve rows, bind their
identity fields, and supply the decoded leg and, if used, the matcher answer.
This fragment neither dispatches an instruction nor settles the whole group.
"""
import re
from port_cli import ID, WIDTH, clean, require
from port_offer import inspect_offer, one
from port_offer_views import Positioned, declaration, members, namespace, relocate
from port_records import extent, full, identifier, number


def project(value,path):
    for key in path.split("."):
        require(isinstance(value,dict) and key in value,"unknown output projection "+path)
        value=value[key]
    return value


def offset(types,record,ref):
    field=full(r"Rec\."+re.escape(record)+r"\.(?P<field>\w+)Off",ref,"word reference")["field"]
    matches=[at for key,kind,at in types[record][2] if key==field]
    require(len(matches)==1 and matches[0]%8==0 and matches[0]+8<=types[record][3],
            "unaligned or invalid word "+ref)
    return matches[0]


def word_expressions(shared,fn,record,types):
    """Expose the .put values to the same typed scalar compiler as the fill.

    Preserve the namespace, imports and formal parameter in a transient tuple
    definition. The destinations come exclusively from the Writes chain.
    """
    spec=full(r"(?P<arg>\(\w+ : [\w.]+\)) : LeanSVM.Writes := (?P<chain>.+) \.nil",
              declaration(shared,fn),"Writes chain")
    offsets,values=[],[]
    for part in spec["chain"].split(" <| "):
        term=full(r"\.put (?P<ref>[\w.]+) (?P<expr>.+)",part,"word store")
        at=offset(types,record,term["ref"])
        require(at not in offsets,"duplicate write destination")
        offsets.append(at)
        values.append(term["expr"])
    require(len(values)>1,"expected word sequence")
    name="portWords_"+identifier(fn)
    require(name not in shared,"occupied tuple helper name")
    ty=" × ".join(["UInt64"]*len(values))
    definition=f"def {name} {spec['arg']} : ({ty}) := ("+", ".join(values)+")"
    ns=namespace(shared)
    mod=shared[:one(r"^end "+re.escape(ns)+r"\s*\Z",shared).start()]+definition+"\nend "+ns+"\n"
    return offsets,mod,ns.split(".")[-1]+"."+name


class Step(Positioned):
    def setup(self,record,market,aliases):
        self.market_name=identifier(market)
        self.market_record=record
        fields=self.types[record][2]
        require(set(aliases)<={key for key,_,_ in fields},"unknown market field")
        names=[identifier(aliases.get(key,key)) for key,_,_ in fields]
        require(len(set(names))==len(names),"duplicate market alias")
        self.physical={at:(name,ty) for name,(_,ty,at) in zip(names,fields,strict=True)}
        self.layout=" ".join(f"{name}:{ty}" for name,ty in self.physical.values())

    def word(self,at):
        terms=[]
        start=at
        while at<start+8:
            require(at in self.physical,"missing typed market member")
            name,ty=self.physical[at]
            require(ty in ("u8","u16","u32","u64") and at+WIDTH[ty]<=start+8,"non-word projection")
            ref=self.market_name+"."+name
            text=ref if ty=="u64" else f"u64({ref})"
            terms.append(text if at==start else f"{text} * {1<<(8*(at-start))}")
            at+=WIDTH[ty]
        return " + ".join(terms)

    def load(self,role,record,reference,base=None,bits=64):
        if base is not None:
            return super().load(role,record,reference,base,bits)
        require(record==self.market_record and bits==64,"expected a market word")
        if reference.startswith("Rec."):
            at=offset(self.types,record,reference)
        else:
            expr=full(r": UInt64 := (?P<n>\d+)",declaration(self.shared,reference),"word constant")
            at=int(expr["n"])
        var="read_"+str(len(self.loads))
        self.lines.append(f"let {var}:u64 = {self.word(at)}")
        self.loads.append(dict(role=self.market_name,record=record,offset=at,bits=bits,binding=var,base=None))
        return var

    def view(self,fn,result):
        # A handler can extend the shared market view by reading additional
        # fields. Resolve that outer structure in the handler namespace.
        src=clean(self.sources[0])
        if not re.search(r"^def "+re.escape(fn)+r"\b",src,re.M):
            ns=namespace(self.shared).split(".")[-1]+"."
            return self.market(fn.removeprefix(ns),self.market_record,result.removeprefix(ns))
        row=full(r": View \(Rec\."+re.escape(self.market_record)+r"\.size\.toNat\) "+re.escape(result)+
                 r" := do return ⟨(?P<values>[^⟩]+)⟩",declaration(src,fn),"extended row")
        parts=row["values"].split(", ")
        fields=members(src,result)
        require(len(parts)==len(fields),"extended row arity")
        out={}
        for (field,kind),expr in zip(fields.items(),parts,strict=True):
            if kind=="UInt64":
                item=full(r"← View\.u64 (?P<ref>[\w.]+)",expr,"extended row word")
                out[field]=self.load("context",self.market_record,item["ref"])
            else:
                ref=full(r"← (?P<fn>[\w.]+)",expr,"nested market view")["fn"]
                ns=namespace(self.shared).split(".")[-1]+"."
                out[field]=self.market(ref.removeprefix(ns),self.market_record,kind.removeprefix(ns))
        return out

    def writes(self,fn,record,value):
        offsets,src,name=word_expressions(self.shared,fn,record,self.types)
        saved=self.sources
        self.sources=[saved[0],src,*saved[2:]]
        try:
            values=self.invoke(name,[value])
        finally:
            self.sources=saved
        require(isinstance(values,(list,tuple)) and len(values)==len(offsets),"write arity")
        return list(zip(offsets,values,strict=True))


def generate(handler,shared,dispatcher,schema,constants,support,lower,*,market,parties,bases,state,
             order,answer=None,aliases=None,prefix="step_"):
    shape=inspect_offer(handler,shared,dispatcher,schema,constants)
    src,lib,layout,cs=map(clean,(handler,shared,schema,constants))
    ctx=Step([handler,shared,*support],constants,layout,lower)
    identifier(prefix)
    require(len(parties)==len(bases)==2 and len({market,*parties})==3,"expected distinct account roles")
    for alias in parties:
        identifier(alias)
    step=declaration(src,shape["unresolved"][2])
    spec=full(
        r": PerAnswer (?P<size>\d+) \(Rec\.(?P<rec>\w+)\.size\.toNat\) (?P<rowty>[\w.]+) "
        r"(?P<posty>\w+) (?P<order>\w+) (?P<answer>\w+) Unit (?P<state>\w+) (?P<result>\w+) where "
        r"row := (?P<row>[\w.]+) position := (?P<pos>\w+) "
        r"step (?P<vars>\w+ _ \w+ \w+ \w+ \w+ \w+) := (?P<fn>\w+) (?P<args>[\w ]+?) "
        r"next (?P<b>\w+) := (?P=b)\.(?P<next>\w+) (?P<writes>.+)",step,"PerAnswer")
    rec=spec["rec"]
    require(rec in ctx.types and ctx.types[rec][3]==shape["record_size"] and
            int(spec["size"])==shape["table_stride"],"callback schema mismatch")
    ctx.setup(rec,market,aliases or {})
    head=one(r"\bfirst := Rec\.(\w+)\.size, size := Rec\.(\w+)\.size, count := (\w+),",lib)
    table,element=head[1],head[2]
    actual,count,tail=extent(layout,ctx.types,cs,table)
    require(actual==element and count==number(cs,head[3]),"table extent changed")
    header=ctx.types[table][3]
    st=members(src if re.search(r"^structure "+spec["state"]+r"\b",src,re.M) else lib,spec["state"])
    require(isinstance(state,dict) and state.keys()==st.keys() and set(st.values())=={"UInt64"},"state shape")
    need=spec["answer"]!="Unit"
    require(need==(shape["answer_bytes"]>0)==(answer is not None),"wrong answer binding")
    names=spec["vars"].split()
    bound=[v for v in names if v!="_"]
    require(len(set(bound))==len(bound)==5+int(need) and (names[3]!="_")==need and
            bound==spec["args"].split(),"invalid callback argument order")
    argtypes=[spec["state"],spec["order"]]+([spec["answer"]] if need else [])+[
        spec["rowty"],spec["posty"],spec["posty"]]
    sig=full(r"(?P<params>(?:\([\w ]+ : [\w.]+\) )+): Scalar "+spec["result"]+r" := do .+",
             declaration(src,spec["fn"]),"step signature")
    require([ty for vs,ty in re.findall(r"\(([\w ]+) : ([\w.]+)\)",sig["params"])
             for _ in vs.split()]==argtypes,"step parameter type mismatch")
    located=[]
    for i,base in enumerate(bases):
        if not re.fullmatch(ID,base):
            place=full(fr"(?P<index>{ID}) \* {shape['table_stride']}",base,"row offset")["index"]
            ctx.lines.extend([f"require {place} < {count} else 35",f"let tail_{i}:u64 = {base}"])
            base=f"tail_{i}"
        located.append(base)
        ctx.lines.extend([f"require {base} <= {tail-shape['table_stride']} else 35",
                          f"require {base} % {shape['table_stride']} == 0 else 35",
                          f"let row_{i}:u64 = {header} + {base}"])
    view=ctx.view(spec["row"],spec["rowty"])
    positions=[ctx.position(spec["pos"],element,spec["posty"],party,f"row_{i}")
               for i,party in enumerate(parties)]
    args=[state,order]+([answer] if need else [])+[view,*positions]
    result=ctx.invoke(namespace(src).split(".")[-1]+"."+spec["fn"],args)
    carried=project(result,spec["next"])
    require(isinstance(carried,dict) and carried.keys()==st.keys(),"next state shape")
    pending=[]
    chain=spec["writes"]
    for role,record,account,base in zip(("market","taker","maker"),(rec,element,element),
                                        (market,*parties),(None,*located),strict=True):
        m=re.match(role+r"Words (\w+) := (\w+) \1\.([\w.]+)(?: |$)",chain)
        require(m,"missing write projection "+role)
        chain=chain[m.end():]
        for at,val in ctx.writes(m[2],record,project(result,m[3])):
            pending.append((account,record,base,at,val))
    require(not chain,"unexpected trailing write callback")
    # All projections, branch guards and next-state snapshots precede stores.
    next_state={}
    for field,value in carried.items():
        name="carry_"+identifier(field)
        ctx.lines.append(f"let {name}:u64 = {value}")
        next_state[field]=name
    writes=[]
    for account,record,base,at,val in pending:
        if base is None:
            alias,ty=ctx.physical[at]
            require(ty=="u64","market write needs a typed word")
            line=f"{account}.{alias} = {val}"
        else:
            line=f"store64(tail({account}), {base} + {at}, {val})"
        ctx.lines.append(line)
        writes.append(dict(role=account,record=record,base=base,offset=at,value=val))
    locals_={m[1] for line in ctx.lines if (m:=re.match(fr"\s*(?:let|var|for) ({ID})\b",line))}
    def rename(text):
        return re.sub(fr"(?<![\w.]){ID}\b",lambda m:prefix+m[0] if m[0] in locals_ else m[0],text)
    for item in ctx.loads:
        item["binding"]=rename(item["binding"])
        if item["base"]:
            item["base"]=rename(item["base"])
    for item in writes:
        item["value"]=rename(item["value"])
        if item["base"]:
            item["base"]=rename(item["base"])
    return dict(selector=shape["selector"],table_indices=shape["table_indices"],lines=relocate(ctx.lines,rename),
                next=relocate(next_state,rename),writes=writes,loads=ctx.loads,calls=ctx.calls,
                market_fields=ctx.layout,generated=False,formal_equivalence=False)
