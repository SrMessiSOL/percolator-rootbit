"""Extract the account shape and wire decoder of a LeanSVM OfferCall.

Never issue a full export for a partial decoder. The handler still needs
checked callbacks for evaluation, filling, reconciliation and settlement.
"""
import re
from port_cli import clean, records, require
from port_records import identifier, number
from port_project import rows


def one(pattern,text):
    matches=list(re.finditer(pattern,text,re.M))
    require(len(matches)==1,"missing or ambiguous offer declaration "+pattern[:55])
    return matches[0]


def inspect_offer(handler,shared,dispatcher,schema,constants):
    src,library,cs=map(clean,(handler,shared,constants))
    types=records(clean(schema))
    group=one(r"^namespace ([\w.]+)\s*$",src)[1]
    dependency=one(r"^namespace ([\w.]+)\s*$",library)[1]
    one("^import "+re.escape(dependency)+r"\s*$",src)
    hit=[t for t,row in rows(dispatcher,constants).items() if row["entry"]==group.split(".")[-1]+".entry"]
    require(len(hit)==1,"unknown entry")
    form=one(r"^def (\w+) : OfferCall (\d+) (\d+) (\d+) (\d+) \(Rec\.(\w+)\.size\.toNat\) (\d+) "
             r"(\w+) (\w+) (\w+) (\w+) [\w. ()\n]+:=\s*⟨(\w+), (\w+), (\w+), (\w+)⟩\s*$",src)
    fixed,base,response,stride=map(int,form.group(2,3,4,5))
    record,span=form[6],int(form[7])
    require(record in types and 0<fixed<256 and base==1 and 0<span<=1232,"invalid group header")
    item=one(r"\bfirst := Rec\.(\w+)\.size, size := Rec\.(\w+)\.size, count := (\w+),",library)
    require(item[1] in types and item[2] in types and stride==types[item[2]][3],"record extent mismatch")
    reads=one(r"^def "+re.escape(form[12])+r" : Reads (\d+) (\d+) (\d+) \(Rec\.(\w+)\.size\.toNat\) (\d+) "
              r"(\w+) (\w+) (\w+) (\w+) where\n((?:[ \t].*\n|\n)+)",src+"\n")
    require(reads.group(*range(1,10))==form.group(2,3,5,6,7,8,9,10,11),"offer read signature changed")
    body=reads[10]
    maximum=one(r"^  max := (\w+)\s*$",body)[1]
    limit=one(r"^abbrev "+re.escape(maximum)+r" : Nat := (\d+) \* (\w+)\.toNat\s*$",library)
    require(limit[2]==item[3],"capacity and table disagree")
    count=number(cs,limit[2])
    capacity=int(limit[1])*count
    require(count>0 and 0<capacity<=255-fixed,"invalid remaining account count")
    signers=sorted(map(int,re.findall(r"Query\.check \(← Query\.signer (\d+)\) Err\.missingRequiredSignature",body)))
    require(signers and len(signers)==body.count("Query.signer") and max(signers)<fixed,"invalid signer query")
    positions=[int(one(r"^  "+role+r" := holdings (\d+)\s*$",body)[1]) for role in ("taker","maker")]
    require(len(set(positions))==2 and max(positions)<fixed,"invalid table accounts")
    require(int(one(r"^  legFirst := (\d+)\s*$",body)[1])==base,"row prefix mismatch")
    leg=one(r"^  leg := (.+)$",body)[1].strip()
    if form[11]=="UInt64":
        require(leg=="do return ← View.u64 0" and span==8,"invalid scalar row")
        fields=[("value",64,0)]
    else:
        struct=one(r"^structure "+re.escape(form[11])+r" where\s+((?:\([\w ]+ : UInt(?:8|64)\)\s+)+)",src)
        props=[(n,int(k)) for names,k in re.findall(r"\(([\w ]+) : UInt(8|64)\)",struct[1]) for n in names.split()]
        view=one(r"^def "+re.escape(leg)+r" : View (\d+) "+re.escape(form[11])+r" := do\s+return ⟨([^⟩]+)⟩\s*$",src)
        require(int(view[1])==span and len(set(n for n,_ in props))==len(props),"row type mismatch")
        reads=view[2].split(", ")
        require(len(reads)==len(props),"missing view arguments")
        fields=[]
        for (n,bits),expr in zip(props,reads,strict=True):
            m=re.fullmatch(r"← View\.u(8|64) ([\w.]+)",expr)
            require(m and int(m[1])==bits,"unsupported row read")
            at=one(r"^abbrev "+re.escape(m[2])+r" : UInt64 := (\d+)\s*$",src+"\n"+library)
            fields.append((n,bits,int(at[1])))
    covered=[i for n,bits,start in fields for i in range(start,start+bits//8)]
    require(sorted(covered)==list(range(span)),"overlapping or incomplete row")
    return dict(selector=hit[0],fixed=fixed,table_indices=positions,signers=signers,capacity=capacity,
                record_size=types[record][3],table_stride=stride,answer_bytes=response,first=base,
                row_bytes=span,fields=fields,unresolved=list(form.group(12,13,14,15)),generated=False)


def emit(view,iterator,names,*,at=None,mutable=()):
    index=identifier(iterator)
    require(set(names)=={n for n,_,_ in view["fields"]} and set(mutable)<=names.keys(),"field set changed")
    require(len(set(names.values()))==len(names),"duplicate names")
    start=f"{view['first']} + {index} * {view['row_bytes']}"
    lines=[]
    if at is not None:
        lines.append(f"let {identifier(at)}:u64 = {start}")
        start=at
    for field,bits,offset in view["fields"]:
        k="var" if field in mutable else "let"
        address=start+(f" + {offset}" if offset else "")
        lines.append(f"{k} {identifier(names[field])}:u64 = wire{bits}({address})")
    return lines
