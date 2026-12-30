"""Typed reduction of simple constructor projections from elaborated Lean.

Constructor identities/arity come from ConstantInfo.ctorInfo in the same
checked environment, never from a guessed '.mk' suffix. This pass resolves
scalar producers, not their physical account storage or runtime effects.
"""
from kernel_word import KernelWord,require

TYPES={"u8":"UInt8","u32_le":"UInt32","u64":"UInt64"}

class KernelValues(KernelWord):
    def __init__(self,graph,sidecar):
        super().__init__(graph)
        require(sidecar.get("schema")==1 and sidecar.get("dispatcher")==graph["dispatcher"],
                "constructor sidecar does not match graph")
        self.ctors={}
        for c in sidecar["constructors"]:
            name=c["name"]
            require(name not in self.ctors and name in self.declarations,"invalid constructor identity")
            d=self.declarations[name]
            require(d["body"] is None and d["type"]==c["type"],"constructor type differs from graph")
            n=c["parameters"]; f=c["fields"]
            require(type(n) is int and type(f) is int and 0<=n<=128 and 0<=f<=128,"invalid constructor arity")
            ty=d["type"]
            for _ in range(n+f):
                binder=self.node(ty)
                require(binder["kind"]=="forall","constructor arity differs from type")
                ty=binder["body"]
            head,_=self.split(ty)
            require(head.get("kind")=="const" and head["name"]==c["inductive"],
                    "constructor result type differs")
            self.ctors[name]=c

    def ref(self,node,env):
        return {"node":node,"environment":list(env)}

    def variable(self,ref):
        n=self.node(ref["node"])
        if n["kind"]!="bvar":return None
        i=n["index"];env=ref["environment"]
        require(type(i) is int and 0<=i<len(env),"open scalar expression")
        return env[i]

    def unwrap(self,ref,rows,depth=0):
        require(depth<64,"pure alias budget")
        var=self.variable(ref)
        if var is not None and var in rows and rows[var]["kind"]=="pure-expression":
            return self.unwrap(rows[var]["value"],rows,depth+1)
        return ref

    def project(self,ref,rows):
        ref=self.unwrap(ref,rows)
        n=self.node(ref["node"])
        if n["kind"]=="proj":
            projection=n
            value=self.ref(n["body"],ref["environment"])
        else:
            h,args=self.split(ref["node"])
            if h.get("kind")!="const" or len(args)!=1:return None
            decl=self.declarations.get(h["name"])
            if not decl or decl["body"] is None:return None
            lam=self.node(decl["body"])
            if lam["kind"]!="lam":return None
            projection=self.node(lam["body"])
            if projection["kind"]!="proj" or self.node(projection["body"])!={"kind":"bvar","index":0}:return None
            require(self.constant(lam["type"],projection["name"]),"projection receiver type differs")
            value=self.ref(args[0],ref["environment"])
        value=self.unwrap(value,rows)
        h,args=self.split(value["node"])
        if h.get("kind")!="const" or h["name"] not in self.ctors:return None
        c=self.ctors[h["name"]]
        # Dependent/parameterized constructors need an explicit type
        # substitution pass; do not infer them from names or offsets.
        require(c["parameters"]==0 and c["inductive"]==projection["name"] and
                len(args)==c["fields"],"unresolved constructor shape")
        i=projection["index"]
        require(type(i) is int and 0<=i<len(args),"projection index outside constructor")
        return self.ref(args[i],value["environment"]),{"constructor":c["name"],"field_index":i}

    def resolve(self,ref,kind,rows,depth=0,trace=()):
        require(depth<64,"scalar reduction budget")
        ref=self.unwrap(ref,rows)
        var=self.variable(ref)
        if var is not None:
            row=rows.get(var)
            if row is None or not self.constant(row["result_type"],TYPES[kind]):return None
            return {"kind":"ssa","value":var,"type":TYPES[kind],"producer":row.get("callee",row["kind"]),
                    "projection_trace":list(trace)}
        selected=self.project(ref,rows)
        if selected is not None:
            child,step=selected
            return self.resolve(child,kind,rows,depth+1,(*trace,step))
        h,a=self.split(ref["node"])
        if h.get("kind")=="const" and not a:
            d=self.declarations.get(h["name"])
            if d and d["body"] is not None and self.constant(d["type"],TYPES[kind]):
                return self.resolve(self.ref(d["body"],()),kind,rows,depth+1,trace)
        # Elaborated OfNat with exact standard instance, not arbitrary
        # user-defined coercion or numeric type class.
        if h.get("kind")=="const" and h["name"]=="OfNat.ofNat" and len(a)==3 and self.constant(a[0],TYPES[kind]):
            lit=self.node(a[1])
            ih,ia=self.split(a[2])
            if (lit["kind"]=="nat" and ih.get("kind")=="const" and ih["name"]==TYPES[kind]+".instOfNat"
                    and len(ia)==1 and self.node(ia[0])==lit):
                v=lit["value"]
                require(isinstance(v,str) and v.isascii() and v.isdecimal() and len(v)<=100,"bad numeral")
                return {"kind":"literal","value":int(v)%2**int(TYPES[kind][4:]),
                        "type":TYPES[kind],"projection_trace":list(trace)}
        return None

    def walk(self,steps,contracts,rows=None):
        rows=dict(rows or {})
        for row in steps:
            if row["kind"]=="branch":
                self.walk(row["then"]["steps"],contracts,rows)
                self.walk(row["otherwise"]["steps"],contracts,rows)
            if row["id"] in contracts:
                contract=contracts[row["id"]]
                origins=[]
                for section in ("payload","signer_seeds"):
                    for i,item in enumerate(contract[section]):
                        kind=item["kind"]
                        if kind in TYPES and "ref" in item:
                            origin=self.resolve(item["ref"],kind,rows)
                            origins.append({"section":section,"operand":i,"origin":origin})
                contract["scalar_origins"]={"status":"resolved" if all(o["origin"] is not None for o in origins) else "unresolved",
                                            "operands":origins,"machine_certified":False}
            rows[row["id"]]=row

def bind_scalar_origins(graph,sidecar,entry):
    contracts={c["operation"]:c for c in entry["cpi_contracts"]}
    KernelValues(graph,sidecar).walk(entry["steps"],contracts)
    return entry


def emit_from_ssa(contract,roles,variables):
    """Translate a transaction CPI using declared typed SSA variables.

    Binding a variable does not implement its defining account load.
    Missing typed coordinates or unsupported signer seed shapes fail closed.
    """
    from kernel_cpi import emit_positional_invoke
    info=contract.get("scalar_origins",{})
    require(info.get("status")=="resolved","unresolved scalar producers")
    mapped=[]
    for row in info["operands"]:
        item=contract[row["section"]][row["operand"]]
        origin=row["origin"]
        if origin["kind"]=="literal":v=str(origin["value"])
        else:
            pair=variables.get(origin["value"])
            require(pair is not None and pair[1]==origin["type"],"missing typed SSA variable")
            v=pair[0]
        mapped.append((item["ref"],item["kind"],v))
    def bind(ref,kind):
        values={v for r,k,v in mapped if r==ref and k==kind}
        require(len(values)<=1,"ambiguous scalar value")
        return next(iter(values)) if values else None
    if not contract["signer_seeds"]:
        return emit_positional_invoke(contract,roles,bind)
    return emit_signed_positions(contract,roles,bind)


def emit_signed_positions(contract,roles,bind):
    """Use the existing Rootbit sign_with form for an explicit PDA role.

    Supports one repeated writable source/authority, a little-endian
    constant word seed expressible as UTF-8, one account-key seed, and
    one explicit byte bump bound to a declared owned u8 account field. All positional and scalar coordinates come
    from the source descriptions. It is not a PDA or CPI theorem.
    """
    import json,re
    from kernel_cpi import SIGNED
    origins=contract.get("account_origins",{})
    require(contract["source_call"]==SIGNED and origins.get("status")=="conditional",
            "unresolved signed CPI account positions")
    require(len(roles)==len(set(roles.values())) if isinstance(roles,dict) else False,"ambiguous layout roles")
    def name(origin):
        require(origin is not None and origin["account_index"] in roles,"missing layout role")
        value=roles[origin["account_index"]]
        require(isinstance(value,str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",value),"bad layout role")
        return value
    require([(m["writable"],m["signer"]) for m in contract["metas"]]==
            [(True,"none"),(False,"none"),(True,"none"),(False,"pda")],"unsupported signed metas")
    program=name(origins["program"])
    source,mint,dest,authority=map(name,origins["metas"])
    require(source==authority and len({program,source,mint,dest})==4 and
            origins["repeated_meta_roles"]==[{"role":3,"same_as":0}],"unsupported repeated signer")
    seed=contract["signer_seeds"]
    require([s["kind"] for s in seed]==["u32_le","key_ptr_32","u8"],"unsupported seed layout")
    first=bind(seed[0]["ref"],"u32_le")
    require(isinstance(first,str) and first.isascii() and first.isdecimal() and 0<=int(first)<2**32,
            "seed word must resolve to a constant")
    raw=int(first).to_bytes(4,"little")
    try:
        string=raw.decode("utf8")
    except UnicodeDecodeError as exc:
        raise ValueError("seed not representable as UTF-8 literal") from exc
    require(string.encode("utf8")==raw,"seed bytes changed")
    ptrs=origins["key_pointers"]
    require(len(ptrs)==1 and ptrs[0]["section"]=="signer_seeds" and ptrs[0]["operand"]==1,"unresolved key seed")
    key=name(ptrs[0]["origin"])+".key"
    def scalar(ref,kind):
        v=bind(ref,kind)
        require(isinstance(v,str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?|[0-9]{1,20}",v),
                "unresolved scalar")
        return v
    bump=scalar(seed[2]["ref"],"u8")
    # Existing Rootbit sign_with accepts an owned byte field, not an SSA
    # input/local. The client must bind physical storage explicitly; the
    # compiler verifies ownership and exact u8 layout on the generated source.
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*\.[A-Za-z_][A-Za-z0-9_]*",bump)
            and bump.split(".",1)[0] in roles.values(),"signed CPI bump needs a typed account field binding")
    payload=contract["payload"]
    require([x["kind"] for x in payload]==["u8","u64","u8"] and payload[0]["literal"]==12,
            "unsupported signed payload")
    amount=scalar(payload[1]["ref"],"u64")
    precision=scalar(payload[2]["ref"],"u8")
    literal=json.dumps(string,ensure_ascii=False)
    return (f"invoke({program}, [write({source}), read({mint}), write({dest}), "
            f"sign_with({authority}, [{literal}, {key}, explicit_bump({bump})])], "
            f"[u8(12), u64({amount}), u8({precision})])")
