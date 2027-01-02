"""Strict lowering of elaborated pure UInt64 functions, not Lean source text.

This is the scalar-expression component of Port CLI. It uses ordinary checked
Rootbit statements to preserve Lean UInt64 wrapping and division-by-zero
semantics. Unsupported expressions, opaque declarations and recursion fail.
The fixture ABI is deliberately not a LeanSVM handler ABI.
"""
MAX = (1 << 64) - 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


class KernelWord:
    def __init__(self, graph):
        require(graph.get("schema") == 1, "expected kernel graph schema 1")
        self.nodes = graph["nodes"]
        self.declarations = {x["name"]: x for x in graph["declarations"]}
        require(len(self.declarations) == len(graph["declarations"]), "duplicate declaration")
        self.graph_rows = graph["rows"]
        self.lines = []
        self.count = 0

    def node(self, i):
        require(type(i) is int and 0 <= i < len(self.nodes), "invalid node reference")
        n = self.nodes[i]
        while n["kind"] == "metadata":
            j = n["body"]
            require(type(j) is int and 0 <= j < i, "invalid metadata edge")
            i, n = j, self.nodes[j]
        return n

    def constant(self, i, name):
        n = self.node(i)
        return n["kind"] == "const" and n["name"] == name

    def edge(self, i, key):
        # Graph validator enforces acyclicity globally; the lowerer also
        # checks index range and has explicit depth/work limits.
        v = self.node(i)[key]
        require(type(v) is int and 0 <= v < len(self.nodes), "invalid term edge")
        return v

    def split(self, i):
        args = []
        for _ in range(128):
            n = self.node(i)
            if n["kind"] != "app":
                return n, list(reversed(args))
            args.append(self.edge(i, "arg"))
            i = self.edge(i, "fn")
        raise ValueError("application nesting limit")

    def function(self, name, args, stack):
        require(name not in stack and len(stack) < 32, "recursive/too-deep definition")
        decl = self.declarations.get(name)
        require(decl and decl["body"] is not None, "unresolved function " + name)
        ty, body = decl["type"], decl["body"]
        for _ in args:
            t, b = self.node(ty), self.node(body)
            require(t["kind"] == "forall" and b["kind"] == "lam"
                    and self.constant(t["type"], "UInt64")
                    and self.constant(b["type"], "UInt64"), "expected explicit UInt64 parameter")
            ty, body = t["body"], b["body"]
        require(self.constant(ty, "UInt64"), "expected exact UInt64 result/arity")
        return self.term(body, tuple(reversed(args)), (*stack,name), 0)

    def op(self, name, a, b):
        if b == "0" and name in ("UInt64.div","UInt64.mod"):
            return "0" if name == "UInt64.div" else a
        self.count += 1
        require(self.count <= 128, "scalar operation budget exceeded")
        t = "word" + str(self.count)
        self.lines.append(f"var {t}:u64 = 0")
        if name == "UInt64.add":
            self.lines += [f"if {a} <= {MAX} - {b}",f"    {t} = {a} + {b}",
                           "else",f"    {t} = {a} - ({MAX} - {b}) - 1","end"]
        elif name == "UInt64.sub":
            self.lines += [f"if {a} >= {b}",f"    {t} = {a} - {b}",
                           "else",f"    {t} = {MAX} - ({b} - {a}) + 1","end"]
        elif name == "UInt64.div":
            self.lines += [f"if {b} != 0",f"    {t} = {a} / {b}","end"]
        elif name == "UInt64.mod":
            self.lines += [f"if {b} == 0",f"    {t} = {a}","else",f"    {t} = {a} % {b}","end"]
        else:
            raise ValueError("unimplemented UInt64 primitive: " + name)
        return t

    def term(self, i, env, stack, depth):
        require(depth < 128, "term nesting limit")
        n = self.node(i)
        if n["kind"] == "bvar":
            index = n["index"]
            require(type(index) is int and 0 <= index < len(env), "open variable")
            return env[index]
        if n["kind"] == "let":
            require(self.constant(n["type"],"UInt64"), "unsupported let type")
            v = self.term(n["value"],env,stack,depth+1)
            return self.term(n["body"],(v,*env),stack,depth+1)
        head,args = self.split(i)
        require(head["kind"] == "const", "unsupported scalar term")
        name = head["name"]
        if name == "UInt64.ofNat":
            require(len(args) == 1, "ofNat arity")
            lit = self.node(args[0])
            if lit["kind"] != "nat":
                literalHead, literalArgs = self.split(args[0])
                require(literalHead["kind"] == "const" and literalHead["name"] == "OfNat.ofNat"
                        and len(literalArgs) == 3 and self.constant(literalArgs[0],"Nat"),
                        "expected canonical Nat literal")
                ih, ia = self.split(literalArgs[2])
                require(ih["kind"] == "const" and ih["name"] == "instOfNatNat"
                        and len(ia) == 1 and self.node(ia[0]) == self.node(literalArgs[1]),
                        "noncanonical Nat numeral instance")
                lit = self.node(literalArgs[1])
            require(lit["kind"] == "nat" and isinstance(lit["value"],str)
                    and lit["value"].isascii() and lit["value"].isdecimal(), "expected Nat literal")
            require(len(lit["value"]) <= 100, "literal size limit")
            return str(int(lit["value"]) & MAX)
        # Full qualified constants and exact arity, not an operator nickname.
        # Instance-driven HAdd etc. are intentionally not guessed.
        if name in ("UInt64.add","UInt64.sub","UInt64.div","UInt64.mod"):
            require(len(args) == 2, "word operator arity")
            return self.op(name,*(self.term(a,env,stack,depth+1) for a in args))
        require(name in self.declarations, "unsupported or external function " + name)
        return self.function(name,[self.term(a,env,stack,depth+1) for a in args],stack)

    def lower(self, selector):
        rows = [r for r in self.graph_rows if r["selector"] == selector]
        require(len(rows) == 1, "missing or duplicate selector")
        entry = self.node(rows[0]["entry"])
        require(entry["kind"] == "const", "entry must be a named declaration")
        result = self.function(entry["name"],["x"],())
        return "\n".join(["program kernel_word","checked integers","input x:u64",
                          "account state signer mut owned result:u64",*self.lines,
                          f"state.result = {result}","accept",""])


def lower(graph, selector):
    return KernelWord(graph).lower(selector)
