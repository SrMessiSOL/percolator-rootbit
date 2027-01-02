"""Lower a word-framed OfferCall CPI with a bound owner and ordered answers.

The caller supplies local variable aliases. Account indices, access flags,
record stride and request order are taken from the Lean modules. This is a
partial lowering. No successful fill or callee behavior is inferred.
"""
import re
from port_cli import clean,require
from port_records import identifier
from port_offer import one,inspect_offer


def decode(handler,shared,dispatcher,schema,constants,wire):
    view=inspect_offer(handler,shared,dispatcher,schema,constants)
    src,defs,cs=map(clean,(handler,wire,constants))
    namespace=one(r"^namespace ([\w.]+)\s*$",defs)[1]
    header=one(r"^@\[inline\] def (\w+)\.headWord \(count : UInt64\) : UInt64 := "
               r"\(count <<< \((\d+) : UInt64\)\) \+ (\d+)\s*$",defs)
    one(r"^import "+re.escape(namespace+"."+header[1])+r"\s*$",src)
    def offset(name):
        return int(one(r"^abbrev "+re.escape(name)+r" : (?:UInt64|Nat) := (\d+)\s*$",defs)[1])
    def indexed(name):
        m=one(r"^abbrev "+re.escape(name)+r" \((\w+) : Nat\) : Nat := (\d+) \+ (\d+) \* \1\s*$",defs)
        return int(m[2]),int(m[3])
    # This family reads one mutable answer account and authenticates its
    # owner against the target. Never grant a signer to a callee here.
    text=one(r"^def "+re.escape(view["unresolved"][1])+r" : Asks .+ where\n([\s\S]+?)\n(?=^@|^def |^end )",src)[1]
    raw=" ".join(text.split())
    prefix,split,body=raw.partition("offerWords ")
    require(split and "offer " in prefix and "look " in prefix,"missing offer callbacks")
    pattern=r"""(?P<word>\w+) := (?P<stores>.+?) \.nil
headSize := (?P<head>\w+\.size)\.toNat offerSize := (?P<stride>\w+\.size)\.toNat
head (?P<read>\w+) _ (?P<count>\w+) := \.put 0 \((?P<request>\w+)\.headWord (?P=count)\) <\| \.put (?P<nonce>[\w.]+) \((?P=read)\.(?P<seq>\w+) \+ 1\) \.nil
program := (?P<program>\d+) accounts := \[(?P<accounts>.+?)\]
answerSpecs := \[\((?P<dest>\d+), \{ writable := true, minSize := UInt64\.ofNat (?P<size>[\w.]+) \}\)\]
answer (?P<arg>\w+) := do Query\.requireLamports (?P=dest)
Query\.check \(\(← Query\.word (?P=dest) 0\) == (?P<magic>\w+)\.toUInt64\) Err\.invalidAccountData
Query\.check \(\(← Query\.word (?P=dest) \(UInt64\.ofNat (?P<echo>[\w.]+)\)\) == (?P=arg)\.(?P=seq) \+ 1\) Err\.invalidAccountData
answers := (?P=dest) answerFirst := (?P<first>[\w.]+) 0
record := do return ⟨← View\.u64 0, ← View\.u64 8⟩"""
    m=re.fullmatch(" ".join(pattern.splitlines()),body)
    require(m and m["request"]==header[1],"unsupported CPI or response checks")
    require(offset(m["head"])==16 and offset(m["nonce"])==offset(m["echo"])==8,"unsupported sequence")
    shift,opcode=int(header[2]),int(header[3])
    require(0<shift<=56 and 0<=opcode<2**shift,"overlapping count bits")
    words={}
    for store in m["stores"].split(" <| "):
        field=re.fullmatch(r"\.put ([\w.]+) "+m["word"]+r"\.(\w+)",store)
        require(field,"unknown offer field")
        pos=offset(field[1])
        require(pos not in words,"overlapping request words")
        words[pos]=field[2]
    stride=offset(m["stride"])
    require(stride==8*len(words)>0 and sorted(words)==list(range(0,stride,8)),"incomplete offer row")
    start,width=indexed(m["first"])
    size=offset(m["size"])
    require(start==16 and width==view["answer_bytes"]==16 and size>start and
            (size-start)%width==0,"answer alignment")
    capacity=(size-start)//width
    require(1<=capacity<=view["capacity"] and opcode+(capacity<<shift)<2**64,"invalid response capacity")
    magic=int(one(r"^def "+m["magic"]+r" +: UInt32 := (0x[0-9a-fA-F]+|\d+)\s*$",cs)[1],0)
    require(0<=magic<2**32,"invalid marker")
    dest,program=int(m["dest"]),int(m["program"])
    metas=[]
    for item in re.split(r"(?<=\)), (?=\()",m["accounts"]):
        pair=re.fullmatch(r"\((\d+), (true|false)\)",item)
        require(pair,"unknown CPI meta")
        metas.append((int(pair[1]),pair[2]=="true"))
    ids=[program,*[i for i,_ in metas]]
    require(len(ids)==len(set(ids)) and all(0<=i<view["fixed"] for i in ids) and
            [i for i,rw in metas if rw]==[dest],"CPI privileges")
    maker=view["table_indices"][1]
    one(r"^ +Query.check \(← Query.same \(\.owner "+str(dest)+r"\) \(\.account "+str(program)+r"\)\) Err.illegalOwner\s*$",src)
    binding=one(r"^ +Query.check \(← Query.same \(\.field "+str(maker)+r" Rec\.(\w+)\.(\w+)Off\) \(\.account "+str(dest)+r"\)\) Err.invalidArgument\s*$",src)
    one(r"^ +requireNotTokenProgram "+str(program)+r"\s*$",src)
    sysvar=int(one(r"^ +requireInstructionsSysvar (\d+)\s*$",src)[1])
    require(metas==[(dest,True),(maker,False),(sysvar,False)],"unsupported CPI order")
    require(src.count("minSize := UInt64.ofNat "+m["size"])==2,"missing preflight")
    return dict(program=program,metas=metas,maker=maker,answer=dest,cap=capacity,selector=view["selector"],
                owner_field=binding[1]+"."+binding[2],start=start,width=width,magic=magic,
                opcode=opcode,scale=1<<shift,fields=[words[i] for i in sorted(words)],complete=False)


def emit_call(plan,roles,field,*,count,nonce,header,echo,error):
    count,nonce,header,echo,field=map(identifier,(count,nonce,header,echo,field))
    require(type(error) is int and 0<=error<2**32,"invalid error code")
    require(len(roles)==len(set(roles)) and all(identifier(n)==n for n in roles),"CPI aliases")
    authority=roles[plan["maker"]]+"."+field
    owner=roles[plan["program"]]
    answer=roles[plan["answer"]]
    args=", ".join(("write" if writable else "read")+"("+roles[index]+")" for index,writable in plan["metas"])
    width=len(plan["fields"])
    words=", ".join(f"offer{i}_{j}" for i in range(plan["cap"]) for j in range(width))
    return [f'let head:u64 = {plan["opcode"]} + {count} * {plan["scale"]}',
            f"let words:u64 = {count} * {width}",
            f"invoke(owner_program({owner}, {answer}, {authority}), [{args}], [u64(head), u64({nonce}), prefix_words(words, {words})])",
            f"require {answer}.lamports != 0 else {error}",
            f'require {answer}.{header} == {plan["magic"]} else {error}',
            f"require {answer}.{echo} == {nonce} else {error}"]
