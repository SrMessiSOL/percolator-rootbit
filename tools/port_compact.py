"""Share pure scalar values and fuse one-use comparisons during CLI emission.

A cache lives only for a single scalar callback. The callback emitter creates
a new statement list for every branch, so local temporaries never escape
their lexical scope. All arguments are immutable for the duration of a
callback. No account read, write or invoke is memoized.
"""
from collections import defaultdict
import re
from port_offer_scalar import OfferRecords


class Shared(OfferRecords):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.regions={}

    def remember(self,key,compute,*args):
        # Retain the list itself so Python cannot recycle region ids.
        code,cache=self.regions.setdefault(id(self.lines),(self.lines,{}))
        if key not in cache:
            cache[key]=compute(*args)
        return cache[key]

    def bind(self,value,kind="u64"):
        return self.remember(("let",value,kind),super().bind,value,kind)

    def call(self,name,values):
        # Resolve names using the actual calling namespace, including
        # explicitly opened methods. Preserve record types and field order.
        def tree(v):
            if isinstance(v,dict):
                return (getattr(v,"ty",None),tuple((k,tree(x)) for k,x in v.items()))
            if isinstance(v,list):
                return tuple(map(tree,v))
            return v
        scope=self.active[-1].split(".")[0] if self.active else None
        return self.remember(("call",scope,name,tree(values)),super().call,name,values)

    def operation(self,op,a,b):
        if isinstance(a,str) and isinstance(b,str):
            if op in ("+","-","|||","^^^") and b=="0":
                return a
            if op in ("+","|||","^^^") and a=="0":
                return b
            if op in ("*","&&","&&&") and "0" in (a,b):
                return "0"
            if op in ("*","/","&&") and b=="1":
                return a
            if op in ("*","&&") and a=="1":
                return b
            if a==b:
                if op in ("-","^^^","<",">","!=","≠"):
                    return "0"
                if op in ("=","==","<=","≤",">=","≥"):
                    return "1"
                if op in ("|||","&&&","&&","||"):
                    return a
            return self.remember(("op",op,a,b),super().operation,op,a,b)
        return super().operation(op,a,b)


def lower(sources,constants,name,values,overflow=34):
    emitter=Shared(sources,constants,overflow)
    result=emitter.call(name,values)
    return emitter.lines,result


INVERSE={"==":"!=","!=":"==",">":"<=","<=":">",">=":"<","<":">="}
CMP=r"(\w+) (==|!=|>=|<=|>|<) (\w+)"
IDENT=re.compile(r"\b[A-Za-z_]\w*\b")


def predicates(lines):
    """Eliminate single-use boolean locals in the same scalar region."""
    sites=defaultdict(list)
    writes=defaultdict(list)
    for i,line in enumerate(lines):
        for token in IDENT.findall(line):
            sites[token].append(i)
        target=re.match(r"\s*(?:var |let )?(\w+)(?::\w+)? = ",line)
        if target:
            writes[target[1]].append(i)
    out=lines.copy()
    drop=set()
    for i in range(len(lines)-3):
        m=re.fullmatch(r"(\s*)var (\w+):u64 = 0",out[i])
        if not m or len(sites[m[2]])!=3:
            continue
        pad,v=m.groups()
        test=re.fullmatch(pad+r"if "+CMP,out[i+1])
        if not test or out[i+2]!=pad+"    "+v+" = 1" or out[i+3]!=pad+"end":
            continue
        j=sites[v][-1]
        if j<=i+3:
            continue
        use=re.fullmatch(r"(\s*(?:if|require) )"+v+r" (==|!=) ([01])( else \d+)?",out[j])
        if not use or any(i<n<j for x in (test[1],test[3]) for n in writes[x]):
            continue
        if any(s.lstrip().startswith(("for ","done","invoke(","store")) for s in out[i+4:j]):
            continue
        sign=test[2] if (use[2]=="==")==(use[3]=="1") else INVERSE[test[2]]
        out[j]=f"{use[1]}{test[1]} {sign} {test[3]}"+(use[4] or "")
        drop.update(range(i,i+4))
    return [line for i,line in enumerate(out) if i not in drop]


def compact(lines):
    from port_compact_bits import compact_bits
    lines=compact_bits(lines)
    for _ in range(5):
        smaller=predicates(lines)
        if smaller==lines:
            break
        lines=smaller
    return lines
