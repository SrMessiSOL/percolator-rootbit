"""First-order Scalar helpers over nested records, updates and tuples.

Accept a subset of already elaborated, pinned modules. Raw UInt64
arithmetic wraps. Checked primitives retain their error paths.
"""
import re
from port_cli import numeric_constant, require
from port_inline import members

OPS={"||":1,"&&":2,"=":3,"==":3,"≠":3,"!=":3,"<":3,"≤":3,">":3,"≥":3,
     "+":4,"-":4,"*":5,"/":5}
PRIM={"Scalar.ite":3,"Scalar.pure":1,"Scalar.require":2,"checkedAdd":2,
      "checkedSub":2,"bpsFloor":2,"bpsCeil":2,"mulDivFloor":3,"mulDivCeil":3,
      "mulHi64":2,"setByte":3}
MAX=str(2**64-1)


class Parser:
    def __init__(self,body,arities):
        self.args=dict(arities)
        self.tokens=re.findall(r"[\w.]+|:=|==|!=|&&|\|\||[^\s]",body)
        self.i=0

    def peek(self):
        return self.tokens[self.i] if self.i<len(self.tokens) else ""

    def pop(self,expected=None):
        word=self.peek()
        require(word and (expected is None or word==expected),
                f"expected {expected} at {self.tokens[max(0,self.i-3):self.i+6]}")
        self.i+=1
        return word

    def eat(self,token):
        if self.peek()==token:
            self.i+=1
            return True
        return False

    def expression(self,lo=0):
        word=self.pop()
        if word in ("(","⟨"):
            values=[self.expression()]
            while self.eat(","):
                values.append(self.expression())
            self.pop(")" if word=="(" else "⟩")
            node=values[0] if word=="(" and len(values)==1 else ("tuple",values)
        elif word=="{":
            origin=self.pop()
            self.pop("with")
            fields={}
            while self.peek()!="}":
                k=self.pop()
                require(k not in fields and k.isidentifier(),"duplicate record update")
                fields[k]=self.expression() if self.eat(":=") else ("value",k)
                self.eat(",")
            self.pop("}")
            node=("update",origin,fields)
        elif word=="if":
            condition=self.expression()
            self.pop("then")
            first=self.expression()
            self.pop("else")
            node=("if",condition,first,self.expression())
        elif word=="do":
            steps=[]
            saved=self.args.copy()
            while self.peek() in ("let","Scalar.require"):
                if self.eat("let"):
                    if self.eat("("):
                        names=[self.pop()]
                        while self.eat(","):
                            names.append(self.pop())
                        self.pop(")")
                    else:
                        names=[self.pop()]
                    require(self.pop() in ("←",":="),"unexpected let")
                    steps.append((names,self.expression()))
                    for n in names:
                        self.args.pop(n,None)
                else:
                    steps.append(([],self.expression()))
            self.eat("return")
            node=("block",steps,self.expression())
            self.args=saved
        elif word=="!":
            node=("!",self.expression(6))
        elif word in self.args:
            node=("call",word,[self.expression(6) for _ in range(self.args[word])])
        else:
            require(re.fullmatch(r"[\w.]+",word),"unsupported value "+word)
            node=("value",word)
        while (prec:=OPS.get(self.peek(),-1))>=lo:
            op=self.pop()
            node=("op",op,node,self.expression(prec+1))
        return node


class Records:
    def __init__(self,modules,constants,overflow):
        self.cs=constants
        self.error=overflow
        self.lines=[]
        self.seq=0
        self.types={"State":dict.fromkeys("abcd","UInt64")}
        self.defs={}
        self.arity=dict(PRIM)
        self.active=[]
        self.parsed={}
        for src in modules:
            for name in re.findall(r"^structure (\w+) where",src,re.M):
                require(name not in self.types,"ambiguous structure "+name)
                self.types[name]=members(src,name)
            declarations=re.split(r"(?m)(?=^(?:@\[|def |structure |end |open |namespace ))",src)
            for d in declarations:
                head=re.fullmatch(r"(?:@\[inline\] )?def (\w+) ((?:\([\w ]+ : \w+\) )*): ([^:]+?) := (.+)"," ".join(d.split()))
                if not head:
                    continue
                name,groups,ret,body=head.groups()
                if not ret.startswith("Scalar ") and ret not in self.types and ret not in ("UInt64","Bool"):
                    continue
                args=[(key,ty) for names,ty in re.findall(r"\(([\w ]+) : (\w+)\)",groups) for key in names.split()]
                require(name not in self.arity,"ambiguous function "+name)
                self.arity[name]=len(args)
                self.defs[name]=(args,ret.removeprefix("Scalar "),body)

    def fresh(self):
        self.seq+=1
        require(self.seq<=1200,"too many SSA values")
        return "calc"+str(self.seq)

    def bind(self,value,kind="u64"):
        name=self.fresh()
        self.lines.append(f"let {name}:{kind} = {value}")
        return name

    def convert(self,value,ty):
        if ty.startswith("(") and ty.endswith(")"):
            types=ty[1:-1].split(" × ")
            require(isinstance(value,list) and len(value)==len(types),"tuple arity")
            return [self.convert(x,t) for x,t in zip(value,types)]
        if ty in self.types:
            fields=self.types[ty]
            if isinstance(value,list):
                require(len(value)==len(fields),"constructor arity "+ty)
                value=dict(zip(fields,value))
            require(isinstance(value,dict) and fields.keys()==value.keys(),"fields of "+ty)
            return {n:self.convert(value[n],t) for n,t in fields.items()}
        require(ty in ("UInt64","UInt8","Bool") and
                (isinstance(value,str) or isinstance(value,tuple) and value[0]=="setByte"),"expected "+ty)
        return value

    def call(self,name,values):
        if name in PRIM:
            return self.primitive(name,*values)
        require(name in self.defs and name not in self.active,"unknown or recursive helper "+name)
        args,ret,body=self.defs[name]
        require(len(values)==len(args),"arity of "+name)
        if name not in self.parsed:
            parser=Parser(("do " if body.startswith("let ") else "")+body,{k:v for k,v in self.arity.items() if k not in dict(args)})
            tree=parser.expression()
            require(not parser.peek(),f"trailing tokens in {name}: {parser.tokens[parser.i:parser.i+10]}")
            self.parsed[name]=tree
        self.active.append(name)
        env={k:self.convert(v,t) for (k,t),v in zip(args,values) if k!="_"}
        result=self.convert(self.evaluate(self.parsed[name],env),ret)
        self.active.pop()
        return result

    def get(self,key,env):
        if key in ("true","false"):
            return "1" if key=="true" else "0"
        if key[0].isdigit():
            n=int(key.replace("_",""),0)
            require(0<=n<=2**64-1,"literal out of range")
            return str(n)
        start,*fields=key.split(".")
        if start not in env:
            return str(numeric_constant(self.cs,key))
        value=env[start]
        for member in fields:
            require(isinstance(value,dict) and member in value,"bad projection "+key)
            value=value[member]
        return value

    def evaluate(self,tree,env):
        tag,*parts=tree
        def read(term):
            return self.evaluate(term,env)
        if tag=="value":
            return self.get(parts[0],env)
        if tag=="tuple":
            return list(map(read,parts[0]))
        if tag=="update":
            value=self.get(parts[0],env)
            require(isinstance(value,dict) and parts[1].keys()<=value.keys(),"invalid record update")
            return {**value,**{k:read(t) for k,t in parts[1].items()}}
        if tag=="block":
            env=env.copy()
            for names,term in parts[0]:
                v=read(term)
                if not names:
                    require(v is None,"discarded value")
                elif len(names)==1:
                    env[names[0]]=v
                else:
                    require(isinstance(v,list) and len(v)==len(names),"tuple binding")
                    env.update(zip(names,v))
            return read(parts[1])
        if tag=="!" or tag=="op":
            if tag=="!":
                return self.operation("=",read(parts[0]),"0")
            return self.operation(parts[0],read(parts[1]),read(parts[2]))
        if tag=="if" or tag=="call" and parts[0]=="Scalar.ite":
            cond,yes,no=parts if tag=="if" else parts[1]
            decision=read(cond)
            if decision in ("1","0"):
                return read(yes if decision=="1" else no)
            outer=self.lines
            self.lines=[]
            a=read(yes)
            left=self.lines
            self.lines=[]
            b=read(no)
            right=self.lines
            self.lines=outer
            result=self.merge(a,b,left,right)
            if not left and not right:
                return result
            if not left or not right:
                sign="==" if left else "!="
                self.lines.extend([f"if {decision} {sign} 1",*("    "+s for s in left+right),"end"])
            else:
                self.lines.extend([f"if {decision} == 1",*("    "+s for s in left),"else",
                                   *("    "+s for s in right),"end"])
            return result
        require(tag=="call","bad expression")
        return self.call(parts[0],list(map(read,parts[1])))

    def merge(self,a,b,left,right):
        if a==b:
            return a
        if isinstance(a,dict) and isinstance(b,list):
            require(len(a)==len(b),"record branch arity")
            b=dict(zip(a,b))
        if isinstance(a,list):
            require(isinstance(b,list) and len(a)==len(b),"branch arity")
            return [self.merge(x,y,left,right) for x,y in zip(a,b)]
        if isinstance(a,dict):
            require(isinstance(b,dict) and a.keys()==b.keys(),"branch schema")
            return {k:self.merge(x,b[k],left,right) for k,x in a.items()}
        if isinstance(b,tuple) and b[0]=="setByte" and b[1]==a:
            require(a in self.walk_layout.packed.values() and b[2].isdigit(),"unsupported packed merge")
            status=self.merge(self.walk_layout.read(int(b[2]),"u8"),b[3],left,right)
            return ("setByte",a,b[2],status)
        require(isinstance(a,str) and isinstance(b,str),"unsupported branch value")
        v=self.fresh()
        self.lines.append(f"var {v}:u64 = 0")
        left.append(f"{v} = {a}")
        right.append(f"{v} = {b}")
        return v

    def operation(self,op,a,b):
        require(isinstance(a,str) and isinstance(b,str),"expected scalar operands")
        if a.isdigit() and b.isdigit() and op in ("*","+","-"):
            x,y=int(a),int(b)
            return str({"+":x+y,"-":x-y,"*":x*y}[op]%(2**64))
        if op in ("&&","||"):
            if op=="&&":
                return self.bind(f"{a} * {b}")
            return self.operation(">",self.bind(f"{a} + {b}"),"0")
        if op in ("*","/"):
            if op=="*":
                return self.bind(f"u64((u128({a}) * u128({b})) % 18446744073709551616)")
            require(b.isdigit() and int(b)>0,"unsupported division")
            return self.bind(f"{a} / {b}")
        v=self.fresh()
        self.lines.append(f"var {v}:u64 = 0")
        if op=="+":
            self.lines.extend([f"if {a} <= {MAX} - {b}",f"    {v} = {a} + {b}","else",
                               f"    {v} = {a} - ({MAX} - {b}) - 1","end"])
        elif op=="-":
            self.lines.extend([f"if {a} >= {b}",f"    {v} = {a} - {b}","else",
                               f"    {v} = {MAX} - ({b} - {a}) + 1","end"])
        else:
            sign={"=":"==","≤":"<=","≥":">=","≠":"!="}.get(op,op)
            self.lines.extend([f"if {a} {sign} {b}",f"    {v} = 1","end"])
        return v

    def primitive(self,name,*args):
        if name=="Scalar.pure":
            return args[0]
        if name=="Scalar.require":
            self.lines.append(f"require {args[0]} == 1 else {args[1]}")
            return None
        if name=="setByte":
            return (name,*args)
        a,b,*tail=args
        if name in ("checkedAdd","checkedSub"):
            plus=name=="checkedAdd"
            check=f"{a} <= {MAX} - {b}" if plus else f"{a} >= {b}"
            self.lines.append(f"require {check} else {self.error}")
            return self.bind(f"{a} + {b}" if plus else f"{a} - {b}")
        product=f"u128({a}) * u128({b})"
        if name=="mulHi64":
            return self.bind(f"u64({product} / 18446744073709551616)")
        require(name in ("mulDivCeil","mulDivFloor","bpsCeil","bpsFloor"),"unknown primitive")
        denom=tail[0] if tail else "10000"
        if not denom.isdigit():
            self.lines.append(f"require {denom} != 0 else {self.error}")
        else:
            require(int(denom)>0,"zero denominator")
        if name.endswith("Ceil"):
            product=f"({product} + u128({denom} - 1))"
        wide=self.bind(f"{product} / u128({denom})","u128")
        self.lines.append(f"require {wide} <= u128({MAX}) else {self.error}")
        return self.bind(f"u64({wide})")
