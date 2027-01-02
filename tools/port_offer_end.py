"""Lower the final pass of a two-table OfferCall from its Lean callbacks.

Callers supply the post-fill state, original Read, and ordered position indices
(packed as one-based four-bit digits, least significant first)
in logical (taker, maker) order. Tables must have validated prefix layouts.
No dispatcher, authorization, filling, or certificate is implied here.
"""
import re

from port_cli import clean, records, require
from port_offer import one
from port_offer_scalar import OfferRecords
from port_offer_views import declaration, members, namespace
from port_records import extent, identifier, number


def match(pattern,text,label):
    m=re.fullmatch(pattern,text)
    require(m,"unsupported "+label)
    return m.groups()


def generate(sources,constants,schema,module,state,reads,accounts,touched,*,prefix="finish",
             head_fields=("cash","locked","mm","im"),overflow=34):
    """Return Rootbit lines for settle, top-up, sums, validation and writes."""
    identifier(prefix)
    require(len(accounts)==len(touched)==2 and accounts[0]!=accounts[1],"invalid table bindings")
    for name in (*accounts,*touched,*head_fields):
        identifier(name)
    require(isinstance(overflow,int) and 0<=overflow<2**32,"invalid overflow mapping")
    src,lib,layout,cs=map(clean,(sources[module],sources["TradeRecords"],schema,constants))
    require(namespace(src).split(".")[-1]==module,"wrong handler namespace")
    call=declaration(src,"call")
    reads_fn,end_fn=match(r": OfferCall [\w. ()]+ := ⟨(\w+), \w+, \w+, (\w+)⟩",call,"OfferCall")
    reader=declaration(src,reads_fn)
    table_fn=one(r"\btaker := (\w+) \d+ ",reader)[1]
    require(one(r"\bmaker := (\w+) \d+ ",reader)[1]==table_fn,"different table layouts")
    head,leg,limit=one(r"first := Rec\.(\w+)\.size, size := Rec\.(\w+)\.size, count := (\w+),",
                       declaration(lib,table_fn)).groups()
    types=records(layout)
    actual,n,_=extent(layout,types,cs,head)
    size,stride=types[head][3],types[leg][3]
    require(actual==leg and n==number(cs,limit) and 0<n<=64 and stride%8==0,"invalid table")
    fields={k:at for k,ty,at in types[leg][2] if ty=="u64"}
    headers={k:identifier(v) for (k,ty,at),v in zip(
        [f for f in types[head][2] if f[1]=="u64"],head_fields,strict=True)}
    require(len(set(headers.values()))==len(headers),"aliased header")
    own=src if re.search(r"(?m)^def "+re.escape(end_fn)+r"\b",src) else lib
    if own is lib:
        opened=one(r"^(?:open|export) "+re.escape(namespace(lib))+r"(?: \(([\w.\s]+)\))?[ \t]*$",src)
        require(opened[1] is None or end_fn in opened[1].split(),"unbound end callback")
    owner=namespace(own).split(".")[-1]
    settle,top,ls,rs,second_arg,check,left,right=match(
        rf": AtEnd {stride} Read Held Unit St \(Top St\) Sums where settle s [a_] _ := (.+?) "
        r"topUp := some (\w+) takerSums := (\w+) makerSums := (\w+) check s [a_] _ t (\w+) := (.+?) "
        r"takerHead c := (.+?) makerHead c := (.+)",declaration(own,end_fn),"AtEnd")
    view,compute,writes,empty=match(
        rf": TopUp {stride} St Held \(Top St\) where view := (\w+) compute (?:maker|_) s p := (.+?) "
        r"next t := t\.s words [t_] := (.+?) empty t := (.+)",declaration(own,top),"TopUp")
    (held,)=match(rf": View {stride} Held := do return ⟨([^⟩]+)⟩",declaration(lib,view),"held view")
    held_fields=members(lib,"Held")
    def offset(expr,syntax):
        (field,)=match(syntax.replace("RECORD",re.escape(leg)),expr,"table field")
        require(field in fields,"unknown word "+field)
        return fields[field]
    loads=[offset(x,r"← View\.u64 Rec\.RECORD\.(\w+)Off") for x in held.split(", ")]
    require(len(loads)==len(held_fields) and set(held_fields.values())=={"UInt64"},"held fields")
    if writes!=".nil":
        word,value=match(r"\.put Rec\."+re.escape(leg)+r"\.(\w+)Off t\.(\w+) \.nil",writes,"top-up writes")
        require(word in fields,"unknown top-up word")
    def sums(fn):
        (slots,)=match(r": List Nat := \[(.+)\]",declaration(lib,fn),"sums")
        return [offset(x,r"Rec\.RECORD\.(\w+)Off\.toNat") for x in slots.split(", ")]
    offsets=[sums(ls),sums(rs)]
    pre,first,second,body=match(
        r"(.*?)match t, "+re.escape(second_arg)+r" with \| \[([\w, ]+)\], \[([\w, ]+)\] => (.+?) "
        r"\| _, _ => (?:Scalar.pure|return) ⟨[0, ]+⟩",check,"sum match")
    bindings=[first.split(", "),second.split(", ")]
    require(list(map(len,bindings))==list(map(len,offsets)),"unreachable sum pattern")
    args=bindings[0]+bindings[1]
    require(len(set(args))==len(args) and not {"s","a"}.intersection(args),"shadowed sum")
    # Specialize Top σ at St, making the anonymous methods first-order.
    (record,)=match(r"\(σ : Type\) where (.+)",declaration(lib,"Top","structure"),"Top")
    methods=[
        "structure PortTop where "+re.sub(r"\bσ\b","St",record),
        "def portSettle (s : St) (a : Read) : Scalar St := "+settle,
        "def portCompute (maker : Bool) (s : St) (p : Held) : Scalar PortTop := "+compute,
        "def portEmpty (t : PortTop) : Bool := "+empty,
        "def portCheck (s : St) (a : Read) ("+" ".join(args)+" : UInt64) : Scalar Sums := "+pre+body]
    extra="\n".join(methods)+"\n"
    mark="end "+namespace(own)
    enriched=own[:own.rindex(mark)]+extra+mark
    class EndRecords(OfferRecords):
        def fresh(self):
            return prefix+super().fresh()
    emitter=EndRecords([enriched if k==owner else text for k,text in sources.items()],cs,overflow)
    lines=emitter.lines
    def invoke(fn,*values):
        return emitter.call(owner+".port"+fn,list(values))
    settled=invoke("Settle",state,reads)
    carry={k:prefix+"state"+str(j) for j,k in enumerate(settled)}
    for k,v in carry.items():
        lines.append(f"var {v}:u64 = {settled[k]}")
    # A partial top-up must reach the first traded market, even if its
    # record lives at the last physical slot. Walk in trade order, with
    # taker then maker, and only then compute the physical table sums.
    require(n<=15,"ordered slot packing")
    for side,sequence in enumerate(touched):
        lines.append(f"var {prefix}{side}bits:u64 = {sequence}")
    lines.append(f"for {prefix}row in 0..8")
    for side,account in enumerate(accounts):
        p=prefix+str(side)
        lines.extend([f"    let {p}index1:u64 = {p}bits % 16",
                      f"    if {p}index1 != 0",f"        require {p}index1 <= {n} else 35",
                      f"        let {p}pos:u64 = ({p}index1 - 1) * {stride}"])
        start=len(lines)
        row={k:emitter.bind(f"load64({account}, {size+at} + {p}pos)") for k,at in zip(held_fields,loads)}
        result=invoke("Compute",str(side),carry,row)
        erase=invoke("Empty",result)
        if writes!=".nil":
            lines.append(f"store64(tail({account}), {p}pos + {fields[word]}, {result[value]})")
        lines.extend([f"if {erase} == 1",f"    for {p}clear in 0..{stride//8}",
                      f"        store64(tail({account}), {p}pos + {p}clear * 8, 0)","    done","end"])
        changed={k:emitter.bind(v) for k,v in result["s"].items() if v!=carry[k]}
        lines.extend(f"{carry[k]} = {v}" for k,v in changed.items())
        lines[start:]=["        "+s for s in lines[start:]]
        lines.extend(["    end",f"    {p}bits = {p}bits / 16"])
    lines.append("done")
    totals=[]
    for side,(account,slots) in enumerate(zip(accounts,offsets)):
        p=prefix+str(side)
        acc=[p+"sum"+str(j) for j in range(len(slots))]
        totals.extend(acc)
        lines.extend(f"var {v}:u64 = 0" for v in acc)
        lines.append(f"for {p}index in 0..{n}")
        for j,(v,at) in enumerate(zip(acc,slots)):
            x=p+"part"+str(j)
            lines.extend([f"    let {x}:u64 = load64({account}, {size+at} + {p}index * {stride})",
                          f"    require {v} <= 18446744073709551615 - {x} else {overflow}",f"    {v} = {v} + {x}"])
        lines.append("done")
    checked=invoke("Check",carry,reads,*totals)
    for account,head_call in zip(accounts,(left,right)):
        fn,*projections=head_call.split()
        keys,puts=match(r"\(([\w ]+) : UInt64\) : LeanSVM.Writes := (.+)",declaration(lib,fn),"head words")
        actuals=dict(zip(keys.split(),[checked[match(r"c\.(\w+)",v,"head projection")[0]]
                                       for v in projections],strict=True))
        assigned=set()
        while puts!=".nil":
            field,key,puts=match(r"\.put Rec\."+re.escape(head)+r"\.(\w+)Off (\w+) (?:<\| )?(.+)",puts,"head put")
            require(field in headers and field not in assigned,"invalid header write")
            assigned.add(field)
            lines.append(f"{account}.{headers[field]} = {actuals[key]}")
        require(assigned==headers.keys(),"incomplete header")
    return lines
