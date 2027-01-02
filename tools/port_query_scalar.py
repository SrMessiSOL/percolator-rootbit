"""First-order Scalar and Bool arithmetic for shared Query programs.

Parse the reachable definitions, including their control flow. Generate
separate branch bodies so division and checked arithmetic cannot execute
in untaken branches. No loops or recursive calls are accepted here.
"""
import re
from port_cli import require, numeric_constant
from port_debit import unique
from port_records import full, identifier


def definition(source,name):
    start=unique(r"^(?:@\[(?:inline|inline, dsl_unroll)\] )?def "+re.escape(name)+r"\b",
                 source,"missing or duplicated helper "+name)
    rest=source[start.end():]
    end=re.search(r"(?m)^(?:@\[|def |theorem |structure |namespace |open |end )",rest)
    return " ".join(rest[:end.start() if end else None].split())


class Queries:
    def __init__(self,modules,cs,overflow):
        self.modules,self.cs,self.overflow=modules,cs,overflow
        self.lines,self.stack=[],[]
        self.depth=self.seq=0

    def emit(self,line):
        self.lines.append("    "*self.depth+line)

    def begin(self,line):
        self.emit(line)
        self.depth+=1

    def end(self,closing="end"):
        self.depth-=1
        self.emit(closing)

    def fresh(self):
        self.seq+=1
        require(self.seq<=250,"excessive helper expansion")
        return "reg"+str(self.seq)

    def bind(self,raw,kind="u64",mutable=False):
        key=self.fresh()
        self.emit(("var" if mutable else "let")+f" {key}:{kind} = {raw}")
        return key

    def choose(self,test,yes,no):
        result=self.bind("0",mutable=True)
        self.begin("if "+test)
        self.emit(result+" = "+yes())
        self.end("else")
        self.depth+=1
        self.emit(result+" = "+no())
        self.end()
        return result

    def signature(self,name):
        short=name.split(".")[-1]
        matches=[module for module,src in self.modules.items()
                 if re.search(r"(?m)^(?:@\[[^\]]+\] )?def "+re.escape(short)+r"\b",src)]
        require(len(matches)==1,"ambiguous or missing helper "+name)
        src=self.modules[matches[0]]
        if "." in name:
            ns=unique(r"^namespace ([\w.]+)\s*$",src,"ambiguous namespace")[1]
            require(("."+ns).endswith("."+name.rsplit(".",1)[0]),"wrong helper namespace")
        fn=full(r"\((?P<args>[\w ]+) : UInt64\) : (?P<type>Scalar UInt64|UInt64|Bool) := (?:do )?(?P<body>.+)",
                definition(src,short),"helper signature "+name)
        return fn["args"].split(),fn["type"],fn["body"]

    def expression(self,raw,env):
        # Miniature precedence parser. All binders must resolve locally.
        tokens=re.findall(r"[\w.]+|:=|<=|>=|==|!=|&&|\|\||\S",raw)
        def take(want=None):
            require(tokens and (want is None or tokens[0]==want),"expected "+str(want)+" in "+raw)
            return tokens.pop(0)
        def atom():
            n=take()
            if n=="(":
                v=expr()
                take(")")
                return v
            if n=="if":
                cond=expr()
                take("then")
                yes=expr()
                if tokens and tokens[0]=="else":
                    take("else")
                    no=expr()
                else:
                    # Lean early return, with the rest of the do-block as else.
                    require(yes[0]=="return" and tokens and tokens[0]=="let","missing else")
                    no=expr()
                return ("choose",cond,yes,no)
            if n=="let":
                key=identifier(take())
                require(take() in ("←",":="),"unsupported local binding")
                value=expr()
                return ("let",key,value,expr())
            if n in ("return","pure"):
                return (n,expr())
            if n.replace("_","").isdigit():
                value=int(n)
                require(0<=value<2**64,"literal too large")
                return ("lit",str(value))
            if n.isupper():
                return ("lit",str(numeric_constant(self.cs,n)))
            if n in env or n not in ("mulDivCeil","Scalar.add") and not any(
                re.search(r"(?m)^(?:@\[[^\]]+\] )?def "+re.escape(n.split(".")[-1])+r"\b",src)
                for src in self.modules.values()):
                return ("ref",n)
            arity={"mulDivCeil":3,"Scalar.add":2}.get(n)
            if arity is None:
                arity=len(self.signature(n)[0])
            return ("call",n,[atom() for _ in range(arity)])
        def expr(minimum=0):
            node=atom()
            prec={"||":1,"&&":2,"==":3,"!=":3,"<":3,"≤":3,"<=":3,">":3,">=":3,"+":4,"-":4,"/":5}
            while tokens and prec.get(tokens[0],-1)>=minimum:
                op=take()
                node=("binary",op,node,expr(prec[op]+1))
            return node
        tree=expr()
        require(not tokens,"unsupported expression suffix in "+raw)
        return self.evaluate(tree,env)

    def evaluate(self,node,env):
        kind,*args=node
        ev=lambda tree:self.evaluate(tree,env)
        if kind=="lit":
            return args[0]
        if kind=="ref":
            require(args[0] in env,"unbound term "+args[0])
            return env[args[0]]
        if kind=="let":
            name,expr,tail=args
            require(name not in env,"shadowed local")
            return self.evaluate(tail,{**env,name:ev(expr)})
        if kind in ("return","pure"):
            return ev(args[0])
        if kind=="choose":
            cond,yes,no=args
            return self.choose(ev(cond)+" != 0",lambda:ev(yes),lambda:ev(no))
        if kind=="call":
            name,children=args
            values=[ev(x) for x in children]
            if name=="Scalar.add":
                a,b=values
                self.emit(f"require {a} <= 18446744073709551615 - {b} else {self.overflow}")
                return self.bind(f"{a} + {b}")
            if name=="mulDivCeil":
                a,b,d=values
                if d.isdecimal():
                    require(int(d)>0,"zero denominator")
                    scale=d
                    inc=str(int(d)-1)
                else:
                    self.emit(f"require {d} != 0 else {self.overflow}")
                    scale=f"u128({d})"
                    inc=f"u128({d} - 1)"
                x=self.bind(f"(u128({a}) * u128({b}) + {inc}) / {scale}","u128")
                self.emit(f"require {x} <= 18446744073709551615 else {self.overflow}")
                return self.bind(f"u64({x})")
            names,_,body=self.signature(name)
            require(name not in self.stack and len(self.stack)<16 and len(set(names))==len(names),"recursive helper")
            self.stack.append(name)
            result=self.expression(body,dict(zip(names,values,strict=True)))
            self.stack.pop()
            return result
        op,lhs,rhs=args
        a=ev(lhs)
        if op=="&&":
            return self.choose(a+" != 0",lambda:ev(rhs),lambda:"0")
        if op=="||":
            return self.choose(a+" != 0",lambda:"1",lambda:ev(rhs))
        b=ev(rhs)
        if op in ("+","-"):
            if op=="+":
                return self.choose(f"{a} <= 18446744073709551615 - {b}",lambda:f"{a} + {b}",
                                   lambda:f"{a} - (18446744073709551615 - {b}) - 1")
            return self.choose(f"{b} <= {a}",lambda:f"{a} - {b}",
                               lambda:f"18446744073709551615 - ({b} - {a}) + 1")
        if op=="/":
            require(b.isdecimal() and int(b)>0,"unsupported division")
            return self.bind(f"{a} / {b}")
        if op=="≤":
            op="<="
        require(op in ("==","!=","<",">",">=","<="),"unknown Scalar operator")
        return self.choose(f"{a} {op} {b}",lambda:"1",lambda:"0")
