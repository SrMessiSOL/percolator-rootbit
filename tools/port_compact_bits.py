"""Opt-in simplification of full, generated Rootbit scalar statement lists.

The input must include all consumers (including output stores). Recognize the
complete generated u64 lane loop, including its high bit. A result can stand
for its nonzero predicate only if every external read is a zero comparison,
possibly through another such OR. Otherwise require an exact value identity.
Leave unrecognized statements, shared scratch words and error paths intact.
"""
from collections import defaultdict
from dataclasses import dataclass
import re

NAME=r"[A-Za-z_][A-Za-z_0-9]*"
WORD=rf"(?:{NAME}|[0-9]+)"
ASSIGN=re.compile(rf"(?:(var|let) )?({NAME})(:u64)? = (.+)")
U64=1<<64


@dataclass(frozen=True)
class Block:
    start: int
    end: int
    op: str
    out: str
    a: str
    b: str
    scratch: tuple


def _power(n):
    return 0<n<U64 and n & (n-1)==0


def _recognize(lines,i):
    """Require exact generated syntax. Never discard extra loop effects."""
    begin=re.fullmatch(rf"( *)var ({NAME}):u64 = ({WORD})",lines[i])
    if not begin:
        return
    pad,out,a=begin.groups()
    if i+6<=len(lines):
        hit=re.fullmatch(pad+rf"if \({a} / ([0-9]+)\) % 2 == 0",lines[i+1])
        if hit and _power(int(hit[1])) and a!=out:
            b=hit[1]
            if lines[i+2:i+6]==[pad+s for s in [f"    {out} = {a} + {b}","else",f"    {out} = {a} - {b}","end"]]:
                return Block(i,i+6,"xor",out,a,b,())
    if a!="0" or i+11>len(lines):
        return
    parts=[re.fullmatch(pad+rf"var ({NAME}):u64 = ({WORD})",s) for s in lines[i+1:i+4]]
    idx=re.fullmatch(pad+rf"for ({NAME}) in 0\.\.63",lines[i+4])
    if not all(parts) or parts[0][2]!="1" or not idx:
        return
    w,l,r=(p[1] for p in parts)
    a,b=parts[1][2],parts[2][2]
    temps=(w,l,r,idx[1])
    if len(set((out,*temps)))!=5 or {a,b}.intersection((out,*temps)):
        return
    for op,digit in [("or",f"((({l} % 2) + ({r} % 2) + 1) / 2)"),
                     ("and",f"(({l} % 2) * ({r} % 2))"),
                     ("xor",f"((({l} % 2) + ({r} % 2)) % 2)")]:
        add=f"{out} = {out} + {digit} * {w}"
        body=["    "+add,f"    {l} = {l} / 2",f"    {r} = {r} / 2",f"    {w} = {w} * 2","done",add]
        if lines[i+5:i+11]==[pad+s for s in body]:
            return Block(i,i+11,op,out,a,b,temps)


def compact_bits(lines: list[str]) -> list[str]:
    """Rewrite only closed generated fragments. No module or selector knowledge."""
    refs=defaultdict(set)
    defs=defaultdict(list)
    # Prove single-bit domains by accounting for every assignment. Only
    # literal writes, exact shift forms, and recognized boolean AND qualify.
    for i,line in enumerate(lines):
        for name in re.findall(rf"\b{NAME}\b",line):
            refs[name].add(i)
        assignment=ASSIGN.fullmatch(line.strip())
        if assignment:
            mode,name,ty,rhs=assignment.groups()
            defs[name].append((i,mode,ty,rhs))
        elif m:=re.match(rf"\s*(?:(?:let|var|for)\s+)?({NAME})(?::\w+)?\s*(?:=(?!=)| in )",line):
            defs[m[1]].append((i,None,None,None))

    def external(block,name):
        return refs[name].difference(range(block.start,block.end))

    blocks=[]
    for i,line in enumerate(lines):
        if not line.lstrip().startswith("var "):
            continue
        block=_recognize(lines,i)
        if block is None or any(external(block,k) for k in block.scratch):
            continue
        # Reject changed or shadowed output bindings. In particular, a
        # numeric read in another scope cannot become a truth-value read.
        if any(not block.start<=j<block.end for j,*_ in defs[block.out]):
            continue
        blocks.append(block)

    # Propagate zero-only demand back through OR input copies. An input to
    # a full-value OR or any other operation is always a numeric read.
    zero_copies=set()
    only_zero=set()
    for block in reversed(blocks):
        uses=external(block,block.out)
        test=rf"(?:if {block.out} (?:==|!=) 0|require {block.out} (?:==|!=) 0 else [0-9]+)"
        if uses and all(j>=block.end and (j in zero_copies or re.fullmatch(test,lines[j].strip())) for j in uses):
            only_zero.add(block.out)
            if block.op=="or":
                zero_copies.update((block.start+2,block.start+3))

    # masks[x]=k guarantees x in {0,k} throughout its scope. A literal
    # zero is also in {0,1}. No assumptions about external inputs.
    masks={}
    for name,stores in defs.items():
        if stores[0][1] not in ("var","let") or stores[0][2]!=":u64":
            continue
        if any(mode or ty for _,mode,ty,_ in stores[1:]):
            continue
        if all(rhs and rhs.isdecimal() for _,_,_,rhs in stores):
            nonzero={int(rhs) for _,_,_,rhs in stores}-{0}
            if len(nonzero)<=1 and _power(k:=next(iter(nonzero),1)):
                masks[name]=k

    def mask(value):
        if value.isdecimal():
            n=int(value)
            return 1 if n==0 else n if _power(n) else None
        return masks.get(value)

    by_start={b.start:b for b in blocks}
    result=[]
    i=0
    while i<len(lines):
        block=by_start.get(i)
        if block is None:
            shift=re.fullmatch(rf"let ({NAME}):u64 = u64\(\(u128\(({NAME})\) \* ([0-9]+)\) % {U64}\)",
                               lines[i].strip())
            if shift and len(defs[shift[1]])==1 and mask(shift[2])==1 and _power(int(shift[3])):
                masks[shift[1]]=int(shift[3])
            result.append(lines[i])
            i+=1
            continue
        v,a,b=block.out,block.a,block.b
        pad=lines[i][:len(lines[i])-len(lines[i].lstrip())]
        repl=None
        if block.op=="or" and v in only_zero:
            # Keep one nonzero operand, avoiding addition of two u64s.
            repl=[f"var {v}:u64 = {a}",f"if {v} == 0",f"    {v} = {b}","end"]
        elif block.op=="xor" and v in only_zero:
            # x XOR y vanishes exactly when x == y.
            repl=[f"var {v}:u64 = 0",f"if {a} != {b}",f"    {v} = 1","end"]
        elif block.op=="and" and 1 in (mask(a),mask(b)):
            if mask(a)!=1:
                a,b=b,a
            operand=b if mask(b)==1 else f"({b} % 2)"
            repl=[f"let {v}:u64 = {a} * {operand}"]
            masks[v]=1
        elif block.op=="or" and (mask(a) or mask(b)):
            if not mask(b):
                a,b=b,a
            # If this lane is clear, adding 0 or its weight cannot carry
            # out of the word. If set, the original value is already right.
            repl=[f"var {v}:u64 = {a}",f"if ({v} / {mask(b)}) % 2 == 0",f"    {v} = {v} + {b}","end"]
        result.extend([pad+s for s in repl] if repl else lines[i:block.end])
        i=block.end
    return result
