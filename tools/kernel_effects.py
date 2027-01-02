"""Typed sequencing of LeanSVM kernel effects.

This is an importer-internal plan, not new Rootbit syntax or an execution
engine. Every leaf keeps its original expression and de Bruijn environment.
No external call, pure expression, pointer operation or CPI is certified.
"""
from collections import Counter
from hashlib import sha256
from kernel_word import KernelWord, require

M = "LeanSVM.SolanaM"
MONAD = "LeanSVM.SolanaM.instMonad"
# Exact ABI entry points; no guessing from selector, program or name suffix.
CPI = {"LeanSVM.CPI.tokenTransferChecked", "LeanSVM.CPI.tokenTransferCheckedSigned",
       "LeanSVM.CPI.tokenInitializeAccount3"}
CPI_CHECK = {"LeanSVM.CPI.checkTokenProg"}

class KernelEffects(KernelWord):
    def app(self, node, name, arity):
        h,a = self.split(node)
        require(h["kind"] == "const" and h["name"] == name and len(a) == arity,
                "expected canonical "+name)
        return a

    def same(self, a, b):
        return self.node(a) == self.node(b)

    def monad(self, node):
        require(self.constant(node,M),"unsupported monad")

    def monad_instance(self, node, conversion):
        m,inst = self.app(node,conversion,2)
        self.monad(m)
        require(self.constant(inst,MONAD),"noncanonical SolanaM instance")

    def monadic_type(self,node,expected):
        result, = self.app(node,M,1)
        require(self.same(result,expected),"monadic result type differs")

    def identifier(self):
        self.count += 1
        require(self.count <= 20000,"effect plan budget exceeded")
        return "v"+str(self.count)

    def ref(self, node, env):
        # The original DAG and its environment are required to interpret
        # this reference. A naked de Bruijn subtree is never a lowered value.
        self.node(node)
        return {"node":node,"environment":list(env)}

    def action(self, i, env, expected, steps, depth=0):
        require(depth < 512,"effect nesting budget exceeded")
        h,a = self.split(i)
        require(h["kind"] == "const","unsupported effect expression")
        name = h["name"]
        if name == "Bind.bind":
            require(len(a)==6,"invalid bind arity")
            self.monad(a[0])
            self.monad_instance(a[1],"Monad.toBind")
            require(self.same(a[3],expected),"bind result type differs")
            k = self.node(a[5])
            require(k["kind"]=="lam" and self.same(k["type"],a[2]),"bind continuation type differs")
            value = self.action(a[4],env,a[2],steps,depth+1)
            return self.action(k["body"],(value,*env),expected,steps,depth+1)
        ident = self.identifier()
        row = {"id":ident,"result_type":expected,"expression":self.ref(i,env)}
        if name == "ite":
            require(len(a)==5,"invalid ite arity")
            self.monadic_type(a[0],expected)
            yes,no = [],[]
            y = self.action(a[3],env,expected,yes,depth+1)
            n = self.action(a[4],env,expected,no,depth+1)
            row.update(kind="branch",condition=self.ref(a[1],env),
                       decision=self.ref(a[2],env),
                       then={"steps":yes,"result":y},otherwise={"steps":no,"result":n})
        elif name == "Pure.pure":
            require(len(a)==4 and self.same(a[2],expected),"invalid pure result")
            self.monad(a[0])
            m,inst = self.app(a[1],"Applicative.toPure",2)
            self.monad(m)
            self.monad_instance(inst,"Monad.toApplicative")
            row.update(kind="pure-expression",value=self.ref(a[3],env))
        else:
            # A call remains uninterpreted until a separate typed lowering
            # supplies its specification, physical representation and proof.
            kind = "cpi-call" if name in CPI else "cpi-check" if name in CPI_CHECK else "unresolved-call"
            row.update(kind=kind,callee=name,args=[self.ref(x,env) for x in a],
                       semantics="unresolved")
        steps.append(row)
        return ident

    def entry_lambda(self,i):
        node = self.node(i)
        if node["kind"] == "const":
            d = self.declarations.get(node["name"])
            require(d and d["body"] is not None,"entry body opaque")
            node = self.node(d["body"])
        require(node["kind"]=="lam" and self.constant(node["type"],"LeanSVM.Ptr"),
                "expected Ptr entry lambda")
        return node

    def lower_effects(self,selector):
        self.count = 0
        rows=[x for x in self.graph_rows if x["selector"]==selector]
        require(len(rows)==1,"missing or duplicate selector")
        entry = self.node(rows[0]["entry"])
        require(entry["kind"]=="const","entry must be named")
        d=self.declarations[entry["name"]]
        sig=self.node(d["type"])
        require(sig["kind"]=="forall" and self.constant(sig["type"],"LeanSVM.Ptr"),
                "expected Ptr entry type")
        result,=self.app(sig["body"],M,1)
        require(self.constant(result,"Unit"),"expected SolanaM Unit")
        outer=self.entry_lambda(rows[0]["entry"])
        body=outer["body"]
        env=("input",)
        wrapper=None
        h,a=self.split(body)
        if h.get("name")=="LeanSVM.Verify.CheckedDispatch.exactly":
            require(len(a)==4 and self.node(a[3])=={"kind":"bvar","index":0},"invalid dispatcher wrapper")
            wrapper={"kind":"checked-exactly","count":self.ref(a[0],env),"error":self.ref(a[2],env)}
            named=self.node(a[1])["kind"]=="const"
            body=self.entry_lambda(a[1])["body"]
            # A named body is closed. An inline lambda retains its outer
            # environment even when it does not reference that outer Ptr.
            env=("input",) if named else ("input","input")
        v=self.node(body)
        require(v["kind"]=="verifiedBody" and v["proofOmitted"] is True,"missing verified body")
        self.monadic_type(v["type"],result)
        steps=[]
        last=self.action(v["body"],env,result,steps)
        return {"selector":selector,"entry":entry["name"],"wrapper":wrapper,
                "specification":self.ref(v["spec"],env),"steps":steps,"result":last,
                "proof_omitted":True,"rootbit_emitted":False,"elf_certified":False}

def plan(graph, selector=None):
    lower=KernelEffects(graph)
    ids=[r["selector"] for r in graph["rows"]]
    require(len(ids)==len(set(ids)),"duplicate selector")
    chosen=ids if selector is None else [selector]
    from kernel_cpi import contracts
    from kernel_accounts import bind_account_origins
    entries=[lower.lower_effects(i) for i in chosen]
    for row in entries:
        row["cpi_contracts"]=contracts(graph,row)
        bind_account_origins(graph,row)
    return {"schema":1,"source":"lean-kernel-dag","entries":entries,
            "executable_lowering":False,"cpi_certified":False}
