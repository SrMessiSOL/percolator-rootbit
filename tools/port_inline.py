"""Small strict evaluator for first-order Lean Scalar helpers on UInt64.
Emit fresh ordinary Rootbit bindings. Calls inline their checked source
definitions. Unknown names, recursive calls and unsupported effects fail.
"""
from dataclasses import dataclass
import re
from port_cli import require, numeric_constant
from port_debit import declaration, unique
from port_records import identifier

TOP = str(2**64-1)


def members(module, ty):
    raw = declaration(module,ty,"structure")
    require(raw.startswith("where "), "expected record")
    raw = raw[6:]
    fields = {}
    while raw:
        m = re.match(r"(?:\(([\w ]+) : (\w+)(?: := (0|false))?\)|(\w+) : (\w+))(?: |$)",raw)
        require(m, "unsupported record declaration")
        require(m[3] is None or (m[2],m[3]) in (("UInt64","0"),("Bool","false")),
                "invalid member default")
        for name in (m[1] or m[4]).split():
            require(name not in fields, "duplicate projection")
            fields[name] = m[2] or m[5]
        raw = raw[m.end():]
    return fields


@dataclass(frozen=True)
class Flag:
    """A Bool projected as a word with value zero or one."""
    word: str


def scalar(value):
    require(isinstance(value,str),"expected numeric scalar")
    return value


class Inline:
    def __init__(self, program, library, constants, overflow):
        namespace = unique(r"^namespace ([\w.]+)\s*$",library,"library namespace")[1]
        unique(r"^import "+re.escape(namespace)+r"\s*$",program,"unbound helper namespace")
        self.modules={"":program,namespace.split(".")[-1]:library}
        self.cs, self.error = constants,overflow
        self.lines, self.stack = [f"let max_value:u64 = {TOP}"],[]
        self.count = 0

    def fresh(self):
        self.count += 1
        require(self.count<=128,"too many inlined values")
        return "tmp"+str(self.count)

    def let(self, expr, kind="u64"):
        v=self.fresh()
        self.lines.append(f"let {v}:{kind} = {expr}")
        return v

    def select(self, cond, yes, no):
        require(isinstance(cond,tuple) and len(cond)==3,"expected comparison")
        a,op,b=cond
        v=self.fresh()
        self.lines.extend([f"var {v}:u64 = {scalar(no)}",f"if {a} {op} {b}",f"    {v} = {scalar(yes)}","end"])
        return v

    def arithmetic(self, op, lhs, rhs):
        if isinstance(lhs,Flag):
            require(op in ("=","==") and type(rhs) is bool,"expected Boolean equality")
            return lhs.word, "==", "1" if rhs else "0"
        a,b=scalar(lhs),scalar(rhs)
        if op in ("≤","<=","=="):
            return (a,"<=" if op=="≤" else op,b)
        # UInt64 operations wrap. Neither branch overflows in checked
        # Rootbit, including underflow in an unselected pure branch.
        v=self.fresh()
        self.lines.append(f"var {v}:u64 = 0")
        if op=="+":
            self.lines.extend([f"if {a} <= max_value - {b}",f"    {v} = {a} + {b}","else",
                               f"    {v} = {a} - (max_value - {b}) - 1","end"])
        else:
            require(op=="-","unsupported arithmetic")
            self.lines.extend([f"if {b} <= {a}",f"    {v} = {a} - {b}","else",
                               f"    {v} = max_value - ({b} - {a}) + 1","end"])
        return v

    def primitive(self, name, args):
        if name=="Scalar.require":
            (a, op, b), error = args
            self.lines.append(f"require {a} {op} {b} else {error}")
            return None
        a,b=map(scalar,args[:2])
        if name=="checkedAdd":
            self.lines.append(f"require {a} <= max_value - {b} else {self.error}")
            return self.let(f"{a} + {b}")
        d = 10000 if name.startswith("bps") else int(scalar(args[2]))
        require(0<d<=int(TOP),"expected positive constant divisor")
        extra=f" + {d-1}" if name.endswith("Ceil") else ""
        v=self.let(f"(u128({a}) * u128({b}){extra}) / {d}","u128")
        self.lines.append(f"require {v} <= u128(max_value) else {self.error}")
        return self.let(f"u64({v})")

    def function(self, namespace, name):
        decl = declaration(self.modules[namespace],name)
        args = []
        while decl.startswith("("):
            match=re.match(r"\(([\w ]+) : (\w+)\) ",decl)
            require(match,"unsupported binder")
            args += [(x,match[2]) for x in match[1].split()]
            decl=decl[match.end():]
        spec=re.fullmatch(r": (UInt64|Scalar UInt64|Scalar Unit) := (?:do )?(.+)",decl)
        require(spec,"unsupported scalar function "+name)
        return args,spec[1],spec[2]

    def apply(self, namespace, name, args):
        key = namespace,name
        require(key not in self.stack and len(self.stack)<20,"recursive or deep scalar helper")
        self.stack.append(key)
        binders,ty,body = self.function(namespace,name)
        env={}
        for (formal,kind),value in zip(binders,args,strict=True):
            if kind=="UInt64":
                scalar(value)
            else:
                fields=members(self.modules[namespace],kind)
                if isinstance(value,list):
                    require(all(t in ("UInt64","Bool") for t in fields.values()),"invalid tuple")
                    value=dict(zip(fields,value,strict=True))
                require(isinstance(value,dict) and value.keys()==fields.keys(),"record arity or field mismatch")
            require(formal not in env,"duplicate binder")
            env[formal]=value
        tokens = re.findall(r"0x[\da-fA-F]+|[\w.]+|:=|<=|==|\S",body)
        def take(want=None):
            require(tokens and (want is None or tokens[0]==want),"expected "+str(want)+" in "+name)
            return tokens.pop(0)

        def atom():
            n=take()
            if n=="(":
                x=expr()
                take(")")
                return x
            if n=="⟨":
                parts=[expr()]
                while tokens and tokens[0]==",":
                    take(",")
                    parts.append(expr())
                take("⟩")
                return parts
            if n=="if":
                test=expr()
                take("then")
                y=expr()
                take("else")
                z=expr()
                return self.select(test,y,z)
            if n in ("true","false"):
                return n=="true"
            if n.isdigit() or n.startswith("0x"):
                val=int(n,0)
                require(0<=val<=int(TOP),"literal too wide")
                return "max_value" if str(val)==TOP else str(val)
            head,*parts=n.split(".")
            if head in env:
                v=env[head]
                for member in parts:
                    require(isinstance(v,dict) and member in v,"unknown projection")
                    v=v[member]
                return v
            if n=="Scalar.require":
                pred=atom()
                return self.primitive(n,[pred,numeric_constant(self.cs,take())])
            builtin={"checkedAdd":2,"bpsFloor":2,"bpsCeil":2,"mulDivFloor":3,"mulDivCeil":3}
            if n in builtin:
                return self.primitive(n,[atom() for _ in range(builtin[n])])
            if n.isupper():
                return str(numeric_constant(self.cs,n))
            ns,symbol=(head,parts[0]) if len(parts)==1 else (namespace,n)
            require(ns in self.modules and len(parts)<=1,"unknown namespace")
            params,_,_=self.function(ns,symbol)
            return self.apply(ns,symbol,[atom() for _ in params])

        def expr():
            v=atom()
            while tokens and tokens[0] in ("+","-","≤","<=","==","="):
                op=take()
                v=self.arithmetic(op,v,atom())
            return v

        while tokens and tokens[0] in ("let","Scalar.require"):
            if tokens[0]=="Scalar.require":
                require(atom() is None and ty=="Scalar Unit","invalid guard statement")
                if not tokens:
                    self.stack.pop()
                    return None
                continue
            take("let")
            tmp=identifier(take())
            require(take() in (":=","←") and tmp not in env,"invalid binding")
            env[tmp]=expr()
        result=expr()
        require(not tokens and (result is None)==(ty=="Scalar Unit"),"unsupported helper suffix")
        self.stack.pop()
        return result
