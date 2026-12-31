"""First-order signed record transform with a tuple-valued Scalar computation.

The query defines all input projections. Function bodies, including
imported ones, are expanded from source. No fallback to a supplied body.
Lean UInt64 arithmetic wraps. Checked Scalar operations reject overflow.
"""
import json
import re

from port_cli import clean, dispatch_target, numeric_constant, records, require
from port_constructor import number
from port_debit import declaration, unique
from port_inline import members
from port_query_scalar import Queries
from port_records import full, identifier, marked, shape_for_close

MAX = 2**64-1
PREC = {"||":1,"&&":2,"==":3,"=":3,"!=":3,"≤":3,"<=":3,">=":3,"<":3,">":3,
        "&&&":4,">>>":5,"+":6,"-":6,"*":7,"/":7}
PRIMITIVE = {"Scalar.add":2,"checkedMul":2,"Scalar.mulDiv":3,"mulDivCeil":3,"Query.Scalar.pure":1}


def word(v):
    require(isinstance(v,str),"word expected")
    return v


def module_name(module):
    return unique(r"^namespace ([\w.]+)\s*$",module,"missing or ambiguous helper namespace")[1]


class Tuples(Queries):
    def __init__(self,src,support,cs,overflow):
        self.main = module_name(src)
        modules = {self.main:src}
        pending = {module_name(block):block for block in support}
        require(len(pending)==len(support) and self.main not in pending,"duplicate support module")
        while pending:
            bound = [n for n in pending if any(re.search(r"(?m)^import "+re.escape(n)+r"\s*$",s)
                     for s in modules.values())]
            require(bound, "unbound support module")
            for name in bound:
                modules[name] = pending.pop(name)
        super().__init__(modules,cs,overflow)
        self.decls = {}
        for module,text in modules.items():
            for m in re.finditer(r"(?m)^@\[(?:inline|noinline)\] def ([\w.]+)\b",text):
                key = module,m[1]
                require(key not in self.decls,"duplicate helper")
                remaining = text[m.end():]
                end = re.search(r"(?m)^(?:@\[|def |theorem |structure |namespace |open |end )",remaining)
                self.decls[key] = " ".join(remaining[:end.start() if end else None].split())

    def resolve(self,module,n):
        if (module,n) in self.decls:
            return module,n
        src = self.modules[module]
        choices = []
        for ns in self.modules:
            if not re.search(r"(?m)^import "+re.escape(ns)+r"\s*$",src):
                continue
            if n.startswith(ns.split(".")[-1]+"."):
                choices.append((ns,n.split(".",1)[1]))
            elif any(n in names.split() for names in re.findall(
                    r"(?m)^open "+re.escape(ns)+r" \(([\w ]+)\)\s*$",src)):
                choices.append((ns,n))
        choices = [key for key in choices if key in self.decls]
        require(len(choices)<=1,"ambiguous helper "+n)
        return choices[0] if choices else None

    def signature_for(self,key):
        require(key in self.decls,"missing scalar helper "+str(key))
        raw = self.decls[key]
        args = {}
        while raw.startswith("("):
            match = re.match(r"\(([\w ]+) : (\w+)\) ",raw)
            require(match,"unsupported formal argument")
            for name in match[1].split():
                require(name not in args,"duplicate formal argument")
                args[name] = match[2]
            raw = raw[match.end():]
        m = re.fullmatch(r": ((?:Query\.Scalar )?(?:\w+|\(UInt64 × UInt64\))) := (.+)",raw)
        require(m,"unsupported scalar declaration "+str(key))
        return args,m[1],m[2]

    def arithmetic(self,op,a,b):
        a,b = word(a),word(b)
        if op in ("&&","||"):
            return self.choose(a+" != 0",lambda:b if op=="&&" else "1",lambda:"0" if op=="&&" else b)
        if op in ("+","-","*","/") and a.isdecimal() and b.isdecimal():
            x,y = int(a),int(b)
            if op=="/":
                return str(x//y if y else 0)
            return str({"+":x+y,"-":x-y,"*":x*y}[op] & MAX)
        if op in ("+","-","*"):
            increment = f" + {MAX+1}" if op=="-" else ""
            expr = f"(u128({a}){increment} {op} u128({b}))"
            return self.bind(f"u64({expr} % {MAX+1})")
        if op=="/":
            if b.isdecimal():
                return "0" if int(b)==0 else self.bind(f"{a} / {b}")
            return self.choose(b+" == 0",lambda:"0",lambda:f"{a} / {b}")
        if op==">>>":
            require(b.isdecimal() and int(b)<64,"unsupported shift")
            return self.bind(f"{a} / {1<<int(b)}")
        if op=="&&&":
            require(b.isdecimal() and 0<int(b)<MAX and not int(b)&(int(b)+1),"expected low bits")
            return self.bind(f"{a} % {int(b)+1}")
        op = {"≤":"<=","=":"=="}.get(op,op)
        require(op in ("==","!=","<","<=",">",">="),"unsupported operator")
        return self.choose(f"{a} {op} {b}",lambda:"1",lambda:"0")

    def primitive(self,name,args):
        args = list(map(word,args))
        if name=="Query.Scalar.pure":
            return args[0]
        a,b = args[:2]
        if name=="Scalar.add":
            self.emit(f"require {a} <= {MAX} - {b} else {self.overflow}")
            return self.bind(f"{a} + {b}")
        expr = f"u128({a}) * u128({b})"
        if name!="checkedMul":
            d = args[2]
            if d.isdecimal():
                require(int(d)>0,"zero fixed divisor")
                scale,extra = d,str(int(d)-1)
            else:
                self.emit(f"require {d} != 0 else {self.overflow}")
                scale,extra = f"u128({d})",f"u128({d} - 1)"
            if name=="mulDivCeil":
                expr = f"({expr} + {extra})"
            expr += f" / {scale}"
        wide = self.bind(expr,"u128")
        self.emit(f"require {wide} <= {MAX} else {self.overflow}")
        return self.bind(f"u64({wide})")

    def error(self,n):
        return self.overflow if n=="Err.arithmeticOverflow" else numeric_constant(self.cs,n)

    def invoke(self,key,values):
        require(key not in self.stack and len(self.stack)<24,"recursive scalar call")
        self.stack.append(key)
        module,_ = key
        args,ty,raw = self.signature_for(key)
        env = dict(zip(args,values,strict=True))
        for n,v in env.items():
            if args[n] in ("UInt64","Bool"):
                word(v)
            else:
                expected = members(self.modules[module],args[n])
                require(isinstance(v,dict) and v.keys()==expected.keys(),"invalid record argument")
        tokens = re.findall(r"0x[\da-fA-F]+|[\w.]+|>>>|&&&|:=|<=|>=|==|!=|&&|\|\||\S",raw)
        def take(want=None):
            require(tokens and (want is None or tokens[0]==want),"expected "+str(want)+" in "+str(key))
            return tokens.pop(0)
        def expr(rank=0):
            v = atom()
            while tokens and PREC.get(tokens[0],-1)>=rank:
                op = take()
                v = self.arithmetic(op,v,expr(PREC[op]+1))
            return v
        def block():
            saved = env.copy()
            while tokens and tokens[0] in ("let","Scalar.require"):
                if take()=="let":
                    n = identifier(take())
                    require(n not in env and take() in (":=","←"),"invalid or shadowed binding")
                    env[n] = expr()
                else:
                    condition = word(atom())
                    self.emit(f"require {condition} != 0 else {self.error(take())}")
            if tokens and tokens[0]=="return":
                take()
            value = expr()
            env.clear()
            env.update(saved)
            return value
        def atom():
            n = take()
            if n in ("(","⟨"):
                items = [expr()]
                while tokens and tokens[0]==",":
                    take()
                    items.append(expr())
                take(")" if n=="(" else "⟩")
                return items[0] if n=="(" and len(items)==1 else tuple(items)
            if n=="←":
                return atom()
            if n=="!":
                return self.arithmetic("==",atom(),"0")
            if n=="do":
                return block()
            if n in ("if","Query.Scalar.ite"):
                condition = word(expr() if n=="if" else atom())
                def branch(keyword):
                    if n=="if":
                        take(keyword)
                        return word(expr())
                    return word(atom())
                return self.choose(condition+" != 0",lambda:branch("then"),lambda:branch("else"))
            if n in PRIMITIVE:
                values = [atom() for _ in range(PRIMITIVE[n])]
                if n=="checkedMul":
                    take("Err.arithmeticOverflow")
                return self.primitive(n,values)
            if n=="true" or n=="false":
                return str(int(n=="true"))
            if n[0].isdigit():
                return str(number(self.cs,n))
            head,*parts = n.split(".")
            if head in env:
                v = env[head]
                for field in parts:
                    if isinstance(v,tuple):
                        require(field.isdecimal() and 0<int(field)<=len(v),"invalid pair index")
                        v = v[int(field)-1]
                    elif isinstance(v,dict) and field in v:
                        v = v[field]
                    else:
                        require(isinstance(v,dict) and head in args,"unsupported projection "+n)
                        v = self.invoke((module,args[head]+"."+field),[v])
                return v
            target = self.resolve(module,n)
            if target is None:
                return str(number(self.cs,n))
            formals,_,_ = self.signature_for(target)
            return self.invoke(target,[atom() for _ in formals])

        if tokens and tokens[0]=="do":
            take()
        value = block()
        require(not tokens, "unsupported tail of "+str(key)+": "+str(tokens[:6]))
        self.stack.pop()
        result = ty.removeprefix("Query.Scalar ")
        if result in ("UInt64","Bool"):
            return word(value)
        require(isinstance(value,tuple),"expected tuple return")
        if result=="(UInt64 × UInt64)":
            require(len(value)==2,"expected pair")
            return tuple(map(word,value))
        fields = members(self.modules[module],result)
        require(all(t=="UInt64" for t in fields.values()),"unsupported output record")
        return dict(zip(fields,map(word,value),strict=True))


FORM = " ".join(r"""
\(_ : UInt64\) : Handler 1 \(Fin (?P<group>\w+)\.count\) 9 (?P<input>\w+) (?P<output>\w+) where
targets := fun _ => (?P<target>\w+)
specs := \[\((?P=target), (?P<record>\w+)\.account \{ writable := true \}\), \((?P<authority>\w+), \{ signer := true \}\)\]
errAlias := (?P<alias>[\w.]+)
read := do check \(\(← ixLen\) == 9\) Err\.invalidInstructionData
check \(\(← (?P=record)\.q\.(?P<status>\w+) (?P=target)\) == (?P<expected>\w+)\) (?P<statusErr>[\w.]+)
check \(← same \((?P=record)\.q\.(?P<owner>\w+) (?P=target)\) \(\.account (?P=authority)\)\) (?P<ownerErr>[\w.]+)
return \{ (?P<reads>.+?) \}
compute := (?P<compute>\w+)
fields := fun _ (?P<s>\w+) (?P<now>\w+) (?P<result>\w+) => (?P=record)\.set \[(?P<stores>[.\w ,]+)\]
event := fun (?P<e>\w+) (?P<slot>\w+) _ => ⟨(?P<tag>\d+), (?P=slot), (?P=e)\.(?P<event>\w+), 0, 0⟩
""".strip().splitlines())


def lower_tuple(handler,record_source,constants,profile,dispatcher,support):
    src,wrapper,tag = dispatch_target(handler,dispatcher,constants)
    schema,cs = map(clean,(record_source,constants))
    group,target,authority = unique(r"^accounts (\w+) := (\w+), (\w+)\s*$",src,"account group").groups()
    h = full(FORM,declaration(src,wrapper[3]),"signed record transform")
    require([group,target,authority,tag]==[h["group"],h["target"],h["authority"],int(h["tag"])],"wrapper changed")
    role,signer = (identifier(profile["roles"][n]) for n in (target,authority))
    require(role!=signer and set(profile["roles"])=={target,authority},"role alias")
    err = profile["errors"]
    require(all(type(v) is int and 0<=v<2**32 for v in err.values()),"invalid error mapping")
    require(str(err["entry"])==wrapper[4] and err["alias"]==numeric_constant(cs,h["alias"]),"entry errors changed")
    magic,bad,layout,size = marked(records(schema),h["record"],cs)
    for name in (*profile["fields"].values(),*profile["gaps"].values()):
        identifier(name)
    shape = shape_for_close(layout,size,0,profile)
    types = {k:t for k,t,_ in layout}
    def ref(name,ty):
        require(types.get(name)==ty and name in profile["fields"],"invalid field "+name)
        return role+"."+profile["fields"][name]
    lines = ["program "+identifier(profile["program"]),"checked integers","input tag:u8 value:u64",
             f"account {role} mut owned {shape}",f"account {signer} signer",
             f"require {role}.lamports != 0 else {err['rent']}",f"require {role}.magic == {magic} else {bad}",
             f"require tag == {tag} else {err['instruction']}",
             f"require {ref(h['status'],'u8')} == {number(cs,h['expected'])} else {numeric_constant(cs,h['statusErr'])}",
             f"require {ref(h['owner'],'pubkey')} == {signer}.key else {numeric_constant(cs,h['ownerErr'])}",
             "let now:u64 = clock_slot()"]
    data = {}
    for p in re.split(r",? (?=\w+ := )",h["reads"]):
        m = re.fullmatch(r"(\w+) := ← (?:arg 1|"+h["record"]+r"\.q\.(\w+) "+target+r")",p)
        require(m and m[1] not in data,"invalid source projection "+p)
        data[m[1]] = ref(m[2],"u64") if m[2] else "value"
    fields = members(src,h["input"])
    require(data.keys()==fields.keys() and all(k=="UInt64" for k in fields.values())
            and list(data.values()).count("value")==1,"incomplete snapshot")
    if isinstance(support,str):
        imports = json.loads(support)
        require(isinstance(imports,dict) and all(isinstance(v,str) for v in imports.values()),
                "expected module map")
        support = list(imports.values())
    require(isinstance(support,(list,tuple)),"expected helper modules")
    emit = Tuples(src,[clean(block) for block in support],cs,err["overflow"])
    compute = emit.main,h["compute"]
    args,ret,_ = emit.signature_for(compute)
    require(list(args.values())==[h["input"],"UInt64"] and ret=="Query.Scalar "+h["output"], "compute signature")
    output = emit.invoke(compute,[data,"now"])
    require(isinstance(output,dict) and h["event"] in data,"missing result or event")
    env = {h["now"]:"now"}
    for key,record in ((h["s"],data),(h["result"],output)):
        env.update({key+"."+n:v for n,v in record.items()})
    writes = {}
    for store in h["stores"].split(", "):
        m = re.fullmatch(r"\.(\w+) ([\w.]+)",store)
        require(m and m[1] not in writes and m[2] in env,"invalid output store")
        value = env[m[2]]
        # Snapshot every direct field before the first write.
        writes[m[1]] = emit.bind(value) if "." in value else value
    lines.extend(emit.lines)
    lines.extend(f"{ref(dest,'u64')} = {value}" for dest,value in writes.items())
    event = data[h["event"]]
    require(event=="value","expected instruction argument in event")
    lines.extend([f"log64({tag}, now, {event}, 0, 0)","accept",""])
    return "\n".join(lines)
