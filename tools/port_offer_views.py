"""Compile one already-positioned OfferCall look callback into Rootbit.

The fixed-role authorization, market ordering, matching of active rows,
empty-row discovery and initialization of the carried state remain the
caller's responsibility. This generates a first-pass fragment and an
isolated harness, never a production instruction or full selector.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from port_cli import ID, clean, records, require
from port_offer import inspect_offer, one
from port_records import extent, full


def declaration(source,name,kind="def"):
    match=one(r"^(?:@\[\w+\] )?"+kind+" "+re.escape(name)+
              r"\b([\s\S]*?)(?=^@\[|^def |^abbrev |^structure |^end |^open )",source)
    return " ".join(match[1].split())


def namespace(src):
    ns=one(r"^namespace ([\w.]+)\s*$",src)[1]
    one(r"^end "+re.escape(ns)+r"\s*\Z",src)
    return ns


def members(src,name):
    text=declaration(src,name,"structure")
    require(text.startswith("where "),"missing record body")
    text=text[6:]
    out={}
    while text:
        m=re.match(r"(?:\(([\w ]+) : ([\w.]+)\)|(\w+) : ([\w.]+))(?: |$)",text)
        require(m,"unsupported field in "+name)
        for n in (m[1] or m[3]).split():
            require(n not in out,"duplicate member")
            out[n]=m[2] or m[4]
        text=text[m.end():]
    return out


def relocate(v,rename):
    if isinstance(v,dict):
        return {k:relocate(x,rename) for k,x in v.items()}
    if isinstance(v,(tuple,list)):
        return type(v)(relocate(x,rename) for x in v)
    require(isinstance(v,str),"non-scalar result")
    return rename(v)


class Positioned:
    def __init__(self,sources,constants,schema,lower):
        self.sources,self.constants=sources,constants
        self.modules={}
        self.shared=clean(sources[1])
        self.types=records(schema)
        self.lower=lower
        self.lines=[]
        self.loads=[]
        self.calls=[]
        for raw in sources:
            src=clean(raw)
            name=namespace(src).split(".")[-1]
            require(name not in self.modules,"ambiguous module")
            self.modules[name]=src

    def invoke(self,name,values):
        code,result=self.lower(self.sources,self.constants,name,values,overflow=34)
        # Each standalone helper has its own local numbering. Preserve
        # incoming bindings and rename only definitions emitted by this call.
        prefix="fn"+str(len(self.calls))+"_"
        names={m[1] for line in code if (m:=re.match(fr"\s*(?:let|var|for) ({ID})\b",line))}
        def rename(text):
            return re.sub(fr"(?<![\w.]){ID}\b",lambda m:prefix+m[0] if m[0] in names else m[0],text)
        self.lines.extend(rename(line) for line in code)
        self.calls.append(name)
        return relocate(result,rename)

    def load(self,role,record,reference,base=None,bits=64):
        size=self.types[record][3]
        if reference.startswith("Rec."):
            name=full(r"Rec\."+re.escape(record)+r"\.(?P<field>\w+)Off",reference,"record offset")["field"]
            positions=[off for field,_,off in self.types[record][2] if field==name]
            require(len(positions)==1,"unresolved field offset "+reference)
            at=positions[0]
        elif reference.isdecimal():
            at=int(reference)
        else:
            m=full(r": UInt64 := (?P<n>\d+)",declaration(self.shared,reference),"constant offset")
            at=int(m["n"])
        # Views read raw little-endian spans. A full word is permitted to
        # cover several packed flags, including a one-byte first member.
        require(bits in (8,16,32,64) and 0<=at<=size-bits//8,"projection outside record")
        where=f"{base} + {at}" if base else str(at)
        var="read_"+str(len(self.loads))
        self.lines.append(f"let {var}:u64 = load{bits}({role}, {where})")
        self.loads.append(dict(role=role,record=record,offset=at,bits=bits,binding=var,base=base))
        return var

    def shape(self,name):
        if "." in name:
            module,record=name.split(".")
            require(module in self.modules,"missing nested record source")
            return members(self.modules[module],record)
        return members(self.shared,name)

    def typed_tuple(self,kind,text,env,role,record):
        fields=self.shape(kind)
        parts=text.split(", ")
        require(len(fields)==len(parts),"view tuple arity")
        result={}
        for (field,ty),expr in zip(fields.items(),parts,strict=True):
            if expr in env:
                ref,val=env[expr]
                require(ref==ty,"nested view type mismatch")
                result[field]=val
            else:
                m=full(r"← View\.u(?P<bits>8|16|32|64) (?P<offset>[\w.]+)",expr,"typed load")
                require(ty=="UInt"+m["bits"],"wrong source width")
                result[field]=self.load(role,record,m["offset"],bits=int(m["bits"]))
        return result

    def market(self,fn,record,result):
        decl=full(r": View \(Rec\."+re.escape(record)+r"\.size\.toNat\) "+re.escape(result)+
                  r" := do (?P<bindings>.*?)return ⟨(?P<values>[^⟩]+)⟩",
                  declaration(self.shared,fn),"aggregate view")
        bindings=decl["bindings"]
        env={}
        while bindings:
            m=re.match(r"let (\w+) : ([\w.]+) := ⟨([^⟩]+)⟩ ",bindings)
            require(m and m[1] not in env,"invalid view binding")
            env[m[1]]=(m[2],self.typed_tuple(m[2],m[3],env,"context",record))
            bindings=bindings[m.end():]
        return self.typed_tuple(result,decl["values"],env,"context",record)

    def position(self,fn,record,result,role,base):
        m=full(r": View (?P<size>\d+) "+re.escape(result)+r" := do return (?P<call>\w+) (?P<args>.+)",
               declaration(self.shared,fn),"position view")
        require(int(m["size"])==self.types[record][3],"position view span")
        reads=list(re.finditer(r"\(← View\.u64 ([\w.]+)\)",m["args"]))
        require(reads and " ".join(item[0] for item in reads)==m["args"],"unsupported projected inputs")
        helper=full(r"\((?P<params>[\w ]+) : UInt64\) : "+re.escape(result)+r" := (?P<body>.+)",
                    declaration(self.shared,m["call"]),"position constructor")
        require(len(reads)==len(helper["params"].split()),"position argument count")
        values=[self.load(role,record,r[1],base) for r in reads]
        name=namespace(self.shared).split(".")[-1]+"."+m["call"]
        fields=self.invoke(name,values)
        require(isinstance(fields,dict),"expected record-valued constructor")
        return fields


def generate(handler,shared,dispatcher,schema,constants,support,lower,*,capture=None):
    shape=inspect_offer(handler,shared,dispatcher,schema,constants)
    src,lib,layout,cs=map(clean,(handler,shared,schema,constants))
    ctx=Positioned([handler,shared,*support],constants,layout,lower)
    source_ns=namespace(src).split(".")[-1]
    read_fn,ask_fn,*_=shape["unresolved"]
    raw=declaration(src,read_fn)
    signature=full(r": Reads \d+ \d+ \d+ \(Rec\.(?P<rec>\w+)\.size\.toNat\) \d+ "
                   r"(?P<header>\w+) (?P<view>\w+) (?P<position>\w+) (?P<wire>\w+) where (?P<body>.+)",
                   raw,"Reads declaration")
    row_fn=one(r"\brow := (\w+) ",raw)[1]
    position_fn=one(r"\bposition := (\w+) ",raw)[1]
    head=one(r"\bfirst := Rec\.(\w+)\.size, size := Rec\.(\w+)\.size, count := (\w+),",lib)
    table,element=head[1],head[2]
    actual,capacity,tail=extent(layout,ctx.types,cs,table)
    from port_records import number
    require(actual==element and capacity==number(cs,head[3]) and 0<capacity<=255
            and shape["table_stride"]==ctx.types[element][3],
            "inconsistent array schema")
    header_size=ctx.types[table][3]
    asks=declaration(src,ask_fn)
    # Follow the six lambda arguments into the scalar call and its state
    # update. The two party roles are taken from Reads, not wire order.
    cb=one(r"(?:fun|look) (\w+) (\w+) (\w+) (\w+) (\w+) (\w+) (?:=>|:=) do "
           r"let \(([\w, ]+)\) ← (\w+) ([\w. ]+?) return \{ (\w+) with ([\w, ]+) \}",asks)
    state,accounts,wire,market,first,second=cb.groups()[:6]
    require(len(set(cb.groups()[:6]))==6 and state==cb[10] and cb[7]==cb[11],"unbound state update")
    updates=cb[7].split(", ")
    require(len(set(updates))==len(updates)==3,"ambiguous returned state")
    args=cb[9].split()
    require(args[-3:]==[market,first,second],"reordered market or positions")
    fun=full(r"\((?P<words>[\w ]+) : UInt64\) \((?P<m>\w+) : "+signature["view"]+
             r"\) \((?P<p>\w+) (?P<q>\w+) : "+signature["position"]+
             r"\) : Scalar \(UInt64 × UInt64 × UInt64\) := do (?P<body>.+)",
             declaration(src,cb[8]),"first-pass scalar signature")
    require(len(fun["words"].split())==len(args)-3,"wrong scalar arity")

    def record_fields(name):
        local=re.search("^structure "+re.escape(name)+r" where\b",src,re.M)
        return members(src if local else lib,name)
    read_fields=record_fields(signature["header"])
    returned=one(r"return ⟨([^⟩]+)⟩ market :=",raw)[1].split(", ")
    require(len(read_fields)==len(returned),"header binding arity")
    projections=dict(zip(read_fields,returned,strict=True))
    # In this accepted Asks signature the state follows the answer
    # and quote types. The type determines available carried words.
    st=one(r"^: Asks \d+ \d+ \d+ \w+ \w+ \w+ \w+ \w+ \w+ (\w+) \w+ ",asks)[1]
    carried=record_fields(st)
    require(all(carried.get(k)=="UInt64" for k in updates),"untyped update")
    ports=shape["table_indices"]
    roles={idx:f"party{i}" for i,idx in enumerate(ports)}
    wire_fields={field:(bits,at) for field,bits,at in shape["fields"]}
    inputs={}
    wire_reads=[]
    scalar=[]
    for arg in args[:-3]:
        parts=arg.split(".")
        require(len(parts)<=2,"unexpected projection")
        name=parts[-1]
        if parts[0]==accounts:
            require(read_fields.get(name)=="UInt64","unresolved header field")
            projected=full(r"← Query\.word (?P<idx>\d+) (?P<offset>[\w.]+)",projections[name],"fixed input")
            idx=int(projected["idx"])
            require(idx in roles,"projection outside table headers")
            scalar.append(ctx.load(roles[idx],table,projected["offset"]))
        else:
            if parts[0]==wire:
                key="value" if len(parts)==1 else name
                require(key in wire_fields and wire_fields[key][0]==64,"unbound wire word")
                wire_reads.append(dict(field=key,offset=wire_fields[key][1],binding="arg"+str(len(inputs))))
            else:
                require(parts[0]==state and carried.get(name)=="UInt64","unknown carried scalar")
            require(arg not in inputs,"duplicate scalar input")
            inputs[arg]="arg"+str(len(inputs))
            scalar.append(inputs[arg])
    require(len(wire_reads)==1,"expected one decoded wire word")
    ref=wire_reads[0]
    wire_declaration=(f"let {ref['binding']}:u64 = wire64({shape['first']} + "
                      f"market_index * {shape['row_bytes']} + {ref['offset']})")
    for i in range(2):
        ctx.lines.extend([f"require idx{i} < {capacity} else 35",
                          f"let row{i}:u64 = {header_size} + u64(idx{i}) * {shape['table_stride']}"])
    view=ctx.market(row_fn,signature["rec"],signature["view"])
    positions=[ctx.position(position_fn,element,signature["position"],roles[idx],f"row{i}")
               for i,idx in enumerate(ports)]
    if capture is not None:
        capture.update(view=view,positions=positions,carried=carried,projections=projections)
    result=ctx.invoke(source_ns+"."+cb[8],[*scalar,view,*positions])
    require(isinstance(result,(list,tuple)) and len(result)==len(updates),"wrong callback output")
    statement=dict(zip(updates,result,strict=True))
    # A diagnostic program with its own ABI and event. It exposes one
    # isolated callback result, never an executable export of the operation.
    header=["program offer_look","checked integers",
            "input idx0:u8 idx1:u8 "+" ".join(v+":u64" for v in inputs.values()),
            f"account context owned data:opaque{shape['record_size']}",
            *(f"account party{i} owned data:opaque{header_size+tail}" for i in range(2))]
    footer=["log64(0, "+", ".join(result)+", 0)","accept",""]
    return dict(selector=shape["selector"],table_indices=ports,view_loads=ctx.loads,callbacks=ctx.calls,
                wire_declaration=wire_declaration,
                external_inputs=inputs,wire_reads=wire_reads,updates=statement,fragment=ctx.lines,
                harness="\n".join([*header,*ctx.lines,*footer]),generated=False,formal_equivalence=False,
                scope=__doc__,unresolved=shape["unresolved"])


def main(argv=None):
    from port_offer_scalar import lower
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("handler",type=Path)
    for option in ("shared","dispatcher","records","constants"):
        parser.add_argument("--"+option,type=Path,required=True)
    parser.add_argument("--support",type=Path,action="append",required=True)
    parser.add_argument("-o","--output",type=Path,required=True)
    args=parser.parse_args(argv)
    paths=[args.handler,args.shared,args.dispatcher,args.records,args.constants,*args.support]
    blobs=[p.read_bytes() for p in paths]
    sources=[b.decode("utf-8") for b in blobs]
    output=generate(*sources[:5],sources[5:],lower)
    output["inputs"]=[dict(module=p.name,sha256=sha256(b).hexdigest())
                      for p,b in zip(paths,blobs,strict=True)]
    with args.output.open("x",encoding="utf-8") as target:
        json.dump(output,target,indent=2)
        target.write("\n")


if __name__=="__main__":
    main()
