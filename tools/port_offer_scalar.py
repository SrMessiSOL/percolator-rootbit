"""Typed first-order Lean Scalar callbacks for a passed-account computation.

Source-derived definitions only. The caller binds UInt words, booleans
encoded as 0/1 and records by field name. Return a Rootbit statement
fragment plus its scalar, tuple, record or Unit value. A fragment alone
does not perform account validation, CPI, table iteration or writeback.
"""
import re
from port_cli import clean, require, numeric_constant
from port_scalar_records import Parser, Records, PRIM, MAX

PREC = {"||":1,"&&":2,"=":3,"==":3,"≠":3,"!=":3,"<":3,"≤":3,"<=":3,">":3,"≥":3,">=":3,
        "|||":4,"^^^":4,"&&&":5,"<<<":6,">>>":6,"+":7,"-":7,"*":8,"/":8,"%":8}
BUILTIN = {**PRIM,"Scalar.add":2,"Scalar.sub":2,"Scalar.mulDiv":3,"checkedMul":3}
CODES = {"Err.invalidAccountData":"32","Err.invalidArgument":"35","Err.invalidInstructionData":"50",
         "Err.illegalOwner":"51"}
WORDS = {"UInt8":8,"UInt16":16,"UInt32":32,"UInt64":64,"Bool":1}
TOKEN = re.compile(r"[\w.]+|:=|<<<|>>>|~~~|\|\|\||&&&|\^\^\^|==|!=|<=|>=|&&|\|\||[^\s]")


class Record(dict):
    """Retain the declared receiver for field notation and parent projections."""
    def __init__(self,ty,fields):
        super().__init__(fields)
        self.ty = ty


class OfferParser(Parser):
    def __init__(self,body,functions,units,methods=None):
        super().__init__("",functions)
        self.tokens = TOKEN.findall(body.replace("∨"," || ").replace("∧"," && "))
        self.units = units
        self.methods = methods or {}

    def method(self,receiver,field):
        arities = self.methods[field]
        require(len(arities)==1,"ambiguous method arity "+field)
        return ("method",receiver,field,[self.expression(9) for _ in range(next(iter(arities)))])

    def pattern(self):
        if self.eat("("):
            parts = [self.pattern()]
            while self.eat(","):
                parts.append(self.pattern())
            self.pop(")")
            return parts
        x = self.pop()
        require(x.isidentifier(),"invalid binder "+x)
        return x

    def local(self,pattern):
        if isinstance(pattern,list):
            for term in pattern:
                self.local(term)
        else:
            self.args.pop(pattern,None)

    def block(self):
        saved = self.args.copy()
        steps = []
        while True:
            if self.eat("let"):
                names = self.pattern()
                if isinstance(names,str) and self.eat("("):
                    param = self.pop()
                    self.pop(":")
                    argtype = self.pop()
                    self.pop(")")
                    self.pop(":")
                    rettype = self.pop()
                    self.pop(":=")
                    visible = self.args.copy()
                    self.local(param)
                    rhs = self.expression()
                    self.args = visible
                    self.args[names] = 1
                    steps.append((names,None,("closure",param,argtype,rettype,rhs)))
                    continue
                ty = self.pop() if self.eat(":") else None
                require(self.pop() in (":=","←"),"expected let binding")
                rhs = self.expression()
                steps.append((names,ty,rhs))
                self.local(names)
            elif self.peek() in self.units and self.peek() in self.args:
                steps.append((None,None,self.expression()))
            else:
                break
        if self.peek() in ("","else",")","⟩",",","}"):
            require(steps and steps[-1][0] is None,"missing callback return")
            result = ("unit",)
        else:
            self.eat("return")
            result = self.expression()
        self.args = saved
        return ("steps",steps,result)

    def branch(self):
        if self.peek() in ("let","return") or self.peek() in self.units:
            return self.block()
        return self.expression()

    def expression(self,lo=0):
        word = self.pop()
        if word in ("(","⟨"):
            if word=="(" and self.eat(")"):
                node = ("unit",)
            else:
                values = [self.expression()]
                while self.eat(","):
                    values.append(self.expression())
                node = values[0] if word=="(" and len(values)==1 else ("tuple",values)
                if self.eat(":"):
                    node = ("typed",self.pop(),node)
                self.pop(")" if word=="(" else "⟩")
        elif word=="{":
            original = None
            if self.i+1<len(self.tokens) and self.tokens[self.i+1]=="with":
                original = self.pop()
                self.pop("with")
            fields = {}
            while self.peek()!="}":
                name = self.pop()
                require(name.isidentifier() and name not in fields,"duplicate or invalid record field")
                fields[name] = self.expression() if self.eat(":=") else ("value",name)
                self.eat(",")
            self.pop("}")
            node = ("update",original,fields) if original else ("record",fields)
        elif word=="if":
            cond = self.expression()
            self.pop("then")
            yes = self.branch()
            no = self.branch() if self.eat("else") else ("unit",)
            node = ("if",cond,yes,no)
        elif word=="do":
            node = self.block()
        elif word=="←":
            node = self.expression(9)
        elif word in ("!","~~~"):
            node = (word,self.expression(9))
        elif word in self.args:
            node = ("call",word,[self.expression(9) for _ in range(self.args[word])])
            if word in ("checkedSub","checkedAdd") and self.peek().startswith(("PErr.","Err.")):
                node[2].append(self.expression(9))
        else:
            require(re.fullmatch(r"[\w.]+",word),"bad term "+word)
            node = ("value",word)
            base,_,field = word.rpartition(".")
            if base and field in self.methods:
                node = self.method(("value",base),field)
        while True:
            if self.peek().startswith(".toUInt"):
                node = ("cast",self.pop()[3:],node)
                continue
            if self.peek().startswith(".") and self.peek()[1:] in self.methods:
                node = self.method(node,self.pop()[1:])
                continue
            prec = PREC.get(self.peek(),-1)
            if prec<lo:
                return node
            op = self.pop()
            node = ("op",op,node,self.expression(prec+1))


def tuple_types(text):
    require(text.startswith("(") and text.endswith(")"),"bad tuple type")
    parts,level,current = [],0,""
    for ch in text[1:-1]:
        if ch=="×" and level==0:
            parts.append(current.strip())
            current = ""
            continue
        level += int(ch=="(")-int(ch==")")
        require(level>=0,"malformed tuple type")
        current+=ch
    require(level==0,"unbalanced type")
    return parts+[current.strip()]


class OfferRecords(Records):
    def __init__(self,sources,cs,overflow=34):
        super().__init__([],clean(cs),overflow)
        self.types.clear()
        self.parents,self.methods = {},{}
        self.names,self.raw,self.opens = {},{},{}
        self.arity = dict(BUILTIN)
        self.aliases = {}
        for raw in sources:
            src = clean(raw)
            matches = re.findall(r"(?m)^namespace ([\w.]+)\s*$",src)
            require(len(matches)==1,"expected one namespace per source")
            ns = matches[0].split(".")[-1]
            require(ns not in self.names,"ambiguous module name")
            self.names[ns] = matches[0]
            self.opens[ns] = []
            for match in re.finditer(r"(?m)^(?:open|export) ([\w. ]+?)(?: \(([\w.\s]+)\))?[ \t]*$",src):
                for opened in match[1].split():
                    self.opens[ns].append((opened,set(match[2].split()) if match[2] else None))
            for d in re.split(r"(?m)(?=^(?:@\[|def |abbrev |structure |end |open |namespace |export |theorem |instance ))",src):
                d = " ".join(d.split())
                record = re.fullmatch(r"structure (\w+)(?: extends ([\w.]+))? where (.+)",d)
                if record:
                    key = ns+"."+record[1]
                    require(key not in self.raw,"duplicate structure")
                    self.raw[key] = record[3]
                    if record[2]:
                        self.parents[key] = record[2]
                    continue
                sig = re.fullmatch(r"(?:@\[(?:inline|noinline)\] )?def ([\w.]+) ((?:\([\w ]+ : [\w.]+\) )*): ([^:]+?) := (.+)",d)
                if not sig:
                    continue
                name,groups,ret,body = sig.groups()
                if not ret.startswith(("Scalar ","(")) and " × " in ret:
                    ret = "("+ret+")"
                if " " in ret and not ret.startswith(("Scalar ","(")):
                    continue
                args = [(k,t) for names,t in re.findall(r"\(([\w ]+) : ([\w.]+)\)",groups) for k in names.split()]
                key = ns+"."+name
                require(key not in self.defs,"duplicate function "+key)
                self.arity[key] = len(args)
                self.defs[key] = (args,ret.removeprefix("Scalar "),body)
        for ns in self.names:
            self.aliases[ns] = {q.split(".",1)[1]:q for q in set(self.defs)|set(self.raw)
                                if q.split(".",1)[0]==ns}
            for qualified in set(self.defs)|set(self.raw):
                origin,local = qualified.split(".",1)
                if origin==ns:
                    continue
                if any(self.names[origin]==op and (only is None or local in only) for op,only in self.opens[ns]):
                    other = self.aliases[ns].get(local)
                    if other and other!=qualified:
                        if other.startswith(ns+"."):
                            continue
                        raise ValueError("ambiguous opened helper "+local)
                    self.aliases[ns][local] = qualified
        for key,(params,_,_) in self.defs.items():
            ty,field = key.rsplit(".",1)
            if ty in self.raw and params and self.qualify(key.split(".")[0],params[0][1])==ty:
                self.methods.setdefault(field,set()).add(len(params)-1)
        for key,parent in list(self.parents.items()):
            self.parents[key] = self.qualify(key.split(".")[0],parent)

    def bindings(self,name):
        """Build synthetic argument records directly from a declaration."""
        ns = name.split(".")[0]
        def shape(ty,path):
            if ty in WORDS:
                return path
            if ty=="Unit":
                return None
            if ty.startswith("("):
                return [shape(t,path+"_"+str(i)) for i,t in enumerate(tuple_types(ty),1)]
            return {k:shape(t,path+"_"+k) for k,t in self.schema(ty).items()}
        return {k:shape(self.qualify(ns,t),k) for k,t in self.defs[name][0]}

    def qualify(self,ns,ty):
        if ty.startswith("("):
            return "("+" × ".join(self.qualify(ns,t) for t in tuple_types(ty))+")"
        return self.aliases[ns].get(ty,ty)

    def schema(self,ty):
        if ty in self.types:
            return self.types[ty]
        require(ty in self.raw,"missing type "+ty)
        ns = ty.split(".")[0]
        fields,body = {},self.raw[ty]
        if ty in self.parents:
            fields.update(self.schema(self.parents[ty]))
        while body:
            m = re.match(r"(?:\(([\w ]+) : ([\w.]+)\)|(\w+) : ([\w.]+))(?: |$)",body)
            require(m,"unsupported structure "+ty+" near "+body[:55])
            for k in (m[1] or m[3]).split():
                require(k not in fields,"duplicate member")
                fields[k] = self.qualify(ns,m[2] or m[4])
            body = body[m.end():]
        self.types[ty] = fields
        return fields

    def convert(self,v,ty):
        if ty=="Unit":
            require(v is None,"expected Unit")
            return v
        if ty in WORDS:
            require(isinstance(v,str) and re.fullmatch(r"\w+(?:\.\w+)*",v),"invalid "+ty+" binding")
            if v.isdecimal():
                require(int(v)<2**WORDS[ty],"out of bounds "+ty)
            return v
        if ty.startswith("("):
            types = tuple_types(ty)
            require(isinstance(v,list) and len(v)==len(types),"result tuple arity")
            return [self.convert(item,t) for item,t in zip(v,types)]
        fields = self.schema(ty)
        if isinstance(v,list):
            v = dict(zip(fields,v,strict=True))
        require(isinstance(v,dict) and v.keys()==fields.keys(),"invalid structure "+ty)
        return Record(ty,{name:self.convert(v[name],t) for name,t in fields.items()})

    def call(self,name,values):
        if name in BUILTIN:
            return self.primitive(name,*values)
        if self.active:
            scope = self.active[-1].split(".")[0]
            name = self.aliases[scope].get(name,name)
        require(name in self.defs and name not in self.active and len(self.active)<32,"unresolved or recursive "+name)
        ns = name.split(".")[0]
        args,ret,body = self.defs[name]
        require(len(args)==len(values),"arity mismatch "+name)
        if name not in self.parsed:
            visible = {**self.arity,**{k:self.arity[v] for k,v in self.aliases[ns].items() if v in self.arity}}
            for n,_ in args:
                visible.pop(n,None)
            units = {"Scalar.require"}
            units.update(k for k in visible if self.defs.get(self.aliases[ns].get(k,k),(None,None))[1]=="Unit")
            parser = OfferParser(body,visible,units,self.methods)
            parser.eat("do")
            tree = parser.block()
            require(not parser.peek(),"unparsed "+name+" suffix: "+str(parser.tokens[parser.i:parser.i+6]))
            self.parsed[name] = tree
        self.active.append(name)
        env = {k:self.convert(v,self.qualify(ns,t)) for (k,t),v in zip(args,values) if k!="_"}
        try:
            result = self.evaluate(self.parsed[name],env)
        finally:
            self.active.pop()
        return self.convert(result,self.qualify(ns,ret))

    def get(self,key,env):
        if key=="Err.arithmeticOverflow":
            return str(self.error)
        if key in CODES:
            return CODES[key]
        if key.startswith("PErr."):
            return str(numeric_constant(self.cs,key))
        if m:=re.fullmatch(r"(.+)\.to(UInt(?:8|16|32|64))",key):
            return self.cast(self.get(m[1],env),m[2])
        if key.split(".")[0] in env:
            first,*path = key.split(".")
            v = env[first]
            for field in path:
                if isinstance(v,list) and field.isdecimal() and 1<=int(field)<=len(v):
                    v = v[int(field)-1]
                elif isinstance(v,dict) and field in v:
                    v = v[field]
                elif isinstance(v,Record) and v.ty in self.parents:
                    base = self.parents[v.ty]
                    require(field=="to"+base.split(".")[-1],"unknown projection "+key)
                    v = self.convert({k:v[k] for k in self.schema(base)},base)
                else:
                    raise ValueError("unknown projection "+key)
            return v
        if key.isidentifier() and key not in ("true","false"):
            # Layout constants can include hex UInt literals.
            hexes = re.findall(r"(?m)^\s*def "+re.escape(key)+r"\s*:\s*UInt(?:8|16|32|64)\s*:=\s*(0x[0-9a-fA-F_]+)\s*$",self.cs)
            if hexes:
                require(len(hexes)==1,"ambiguous constant "+key)
                return self.convert(str(int(hexes[0],16)),"UInt64")
        return super().get(key,env)

    def cast(self,v,ty):
        require(ty in WORDS and ty!="Bool" and isinstance(v,str),"unsupported cast")
        if ty=="UInt64":
            return v
        size = 2**WORDS[ty]
        return str(int(v)%size) if v.isdecimal() else self.bind(f"{v} % {size}")

    def evaluate(self,tree,env):
        tag,*args = tree
        if tag=="method":
            obj = self.evaluate(args[0],env)
            require(isinstance(obj,Record),"missing receiver type "+args[1])
            return self.call(obj.ty+"."+args[1],[obj]+[self.evaluate(a,env) for a in args[2]])
        if tag=="closure":
            param,ty,ret,body = args
            captured = env.copy()
            ns = self.active[-1].split(".")[0]
            def closure(x):
                value = self.convert(x,self.qualify(ns,ty))
                return self.convert(self.evaluate(body,{**captured,param:value}),self.qualify(ns,ret))
            return closure
        if tag=="call" and callable(env.get(args[0])):
            return env[args[0]](*(self.evaluate(a,env) for a in args[1]))
        if tag=="update":
            origin = self.get(args[0],env)
            result = super().evaluate(tree,env)
            return self.convert(result,origin.ty) if isinstance(origin,Record) else result
        if tag=="unit":
            return None
        if tag=="record":
            return {k:self.evaluate(v,env) for k,v in args[0].items()}
        if tag=="cast":
            return self.cast(self.evaluate(args[1],env),args[0])
        if tag=="typed":
            return self.convert(self.evaluate(args[1],env),self.qualify(self.active[-1].split(".")[0],args[0]))
        if tag=="~~~":
            return self.operation("^^^",self.evaluate(args[0],env),MAX)
        if tag=="steps":
            local = env.copy()
            def bind(names,v):
                if isinstance(names,list):
                    require(isinstance(v,list) and len(names)==len(v),"destructuring arity")
                    for k,item in zip(names,v):
                        bind(k,item)
                elif names is None:
                    require(v is None,"unexpected discarded value")
                elif names!="_":
                    local[names] = v
            for names,ty,term in args[0]:
                value = self.evaluate(term,local)
                if ty:
                    value = self.convert(value,self.qualify(self.active[-1].split(".")[0],ty))
                bind(names,value)
            return self.evaluate(args[1],local)
        return super().evaluate(tree,env)

    def operation(self,op,a,b):
        if isinstance(a,str) and isinstance(b,str) and a.isdecimal() and b.isdecimal():
            x,y = int(a),int(b)
            compare = {"=":x==y,"==":x==y,"!=":x!=y,"≠":x!=y,"<":x<y,">":x>y,
                       "<=":x<=y,"≤":x<=y,">=":x>=y,"≥":x>=y}
            if op in compare:
                return str(int(compare[op]))
        if op in ("&&&","|||","^^^"):
            require(isinstance(a,str) and isinstance(b,str),"expected bit operands")
            # The unified source language has no raw infix bit operators.
            # Extract one word lane at a time using only unsigned arithmetic.
            # Each contribution is disjoint, so the running sum fits u64.
            if a.isdecimal():
                a,b=b,a
            fixed=int(b) if b.isdecimal() else None
            if fixed is not None and op=="&&&" and fixed & (fixed+1)==0:
                return a if fixed==2**64-1 else self.bind(f"{a} % {fixed+1}")
            if fixed is not None and op=="^^^" and fixed>0 and fixed & (fixed-1)==0:
                v=self.fresh()
                self.lines.extend([f"var {v}:u64 = {a}",f"if ({a} / {fixed}) % 2 == 0",
                    f"    {v} = {a} + {fixed}","else",f"    {v} = {a} - {fixed}","end"])
                return v
            v,weight,left,right,index=(self.fresh() for _ in range(5))
            x,y=f"({left} % 2)",f"({right} % 2)"
            digit={"&&&":f"({x} * {y})","|||":f"(({x} + {y} + 1) / 2)",
                   "^^^":f"(({x} + {y}) % 2)"}[op]
            # Process all but the high bit in a bounded loop. Stop doubling
            # at 2^63, then consume the last bit without overflowing the word.
            self.lines.extend([f"var {v}:u64 = 0",f"var {weight}:u64 = 1",
                f"var {left}:u64 = {a}",f"var {right}:u64 = {b}",
                f"for {index} in 0..63",f"    {v} = {v} + {digit} * {weight}",
                f"    {left} = {left} / 2",f"    {right} = {right} / 2",
                f"    {weight} = {weight} * 2","done",f"{v} = {v} + {digit} * {weight}"])
            return v
        if op in (">>>","<<<"):
            require(b.isdecimal() and 0<=int(b)<64,"expected a fixed shift")
            scale = 1<<int(b)
            if not int(b):
                return a
            if op==">>>":
                return self.bind(f"{a} / {scale}")
            return self.bind(f"u64((u128({a}) * {scale}) % 18446744073709551616)")
        if op in ("/","%") and not b.isdecimal():
            v = self.fresh()
            fallback = "0" if op=="/" else a
            self.lines.extend([f"var {v}:u64 = {fallback}",f"if {b} != 0",f"    {v} = {a} {op} {b}","end"])
            return v
        if op=="%":
            return self.bind(f"{a} % {b}") if int(b) else a
        if op=="/" and b=="0":
            return "0"
        require(op in PREC,"unsupported operation")
        return super().operation(op,a,b)

    def primitive(self,name,*values):
        if name in ("checkedSub","checkedAdd") and len(values)==3:
            a,b,error = values
            require(error.isdecimal() and int(error)<2**32,"invalid arithmetic error")
            plus = name=="checkedAdd"
            check = f"{a} <= {MAX} - {b}" if plus else f"{a} >= {b}"
            self.lines.append(f"require {check} else {error}")
            return self.bind(f"{a} + {b}" if plus else f"{a} - {b}")
        if name=="checkedMul":
            a,b,error = values
            product = self.bind(f"u128({a}) * u128({b})","u128")
            self.lines.append(f"require {product} <= u128({MAX}) else {error}")
            return self.bind(f"u64({product})")
        name = {"Scalar.add":"checkedAdd","Scalar.sub":"checkedSub","Scalar.mulDiv":"mulDivFloor"}.get(name,name)
        if name in ("mulDivFloor","mulDivCeil") and values[2]=="0":
            self.lines.append(f"require 0 != 0 else {self.error}")
            return "0"
        return super().primitive(name,*values)


def lower(sources,constants,name,values,overflow=34):
    require(isinstance(overflow,int) and 0<=overflow<2**32,"invalid overflow mapping")
    emitter = OfferRecords(sources,constants,overflow)
    if name not in emitter.defs:
        possible = [n for n in emitter.defs if name.endswith("."+n) or n.endswith("."+name)]
        require(len(possible)==1,"missing or ambiguous entry "+name)
        name = possible[0]
    result = emitter.call(name,values)
    return emitter.lines,result
