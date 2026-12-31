"""Typed reduction of simple constructor projections from elaborated Lean.

Constructor identities/arity come from ConstantInfo.ctorInfo in the same
checked environment, never from a guessed '.mk' suffix. Literal-offset
loads have conditional coordinates. Full handler ordering still matters.
"""
import re
from kernel_word import require
from kernel_accounts import AccountOrigins,NEXT,NONDUP

TYPES={"u8":"UInt8","u32_le":"UInt32","u64":"UInt64"}

class KernelValues(AccountOrigins):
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

    def canonical_beq(self,instance,ty):
        # Lean 4.36 derives primitive BEq through the linear order package.
        # A local BEq instance could give the same syntax different semantics.
        for name in ("Std.PreorderPackage.toBEq",
                     "Std.LinearPreorderPackage.toPreorderPackage",
                     "Std.LinearOrderPackage.toLinearPreorderPackage"):
            h,args=self.split(instance)
            if (h.get("kind")!="const" or h["name"]!=name or len(args)!=2
                    or not self.constant(args[0],ty)):
                return False
            instance=args[1]
        return self.constant(instance,"instLinearOrderPackage"+ty)

    def choice(self,args,env,kind,rows,depth,trace):
        """One pure word selection. Keep both producers and the exact test."""
        ty=TYPES[kind]
        if len(args)!=5 or not self.constant(args[0],ty):return None
        _,condition,decision,yes,no=args
        h,eq=self.split(condition)
        if (h.get("kind")!="const" or h["name"]!="Eq" or len(eq)!=3
                or not self.constant(eq[0],"Bool") or not self.constant(eq[2],"Bool.true")):
            return None
        h,da=self.split(decision)
        if h.get("kind")!="const" or h["name"]!="instDecidableEqBool" or da!=eq[1:]:
            return None
        h,beq=self.split(eq[1])
        if (h.get("kind")!="const" or h["name"]!="BEq.beq" or len(beq)!=4
                or not self.constant(beq[0],ty) or not self.canonical_beq(beq[1],ty)):
            return None
        operands=[self.resolve(self.ref(i,env),kind,rows,depth+1,allow_choice=False)
                  for i in (*beq[2:],yes,no)]
        if any(o is None for o in operands):return None
        lhs,rhs,on_true,on_false=operands
        return {"kind":"select-eq","type":ty,"lhs":lhs,"rhs":rhs,
                "then":on_true,"otherwise":on_false,"projection_trace":list(trace)}

    def resolve(self,ref,kind,rows,depth=0,trace=(),allow_choice=True):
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
            return self.resolve(child,kind,rows,depth+1,(*trace,step),allow_choice)
        h,a=self.split(ref["node"])
        if allow_choice and h.get("kind")=="const" and h["name"]=="ite":
            return self.choice(a,ref["environment"],kind,rows,depth,trace)
        if h.get("kind")=="const" and not a:
            d=self.declarations.get(h["name"])
            if d and d["body"] is not None and self.constant(d["type"],TYPES[kind]):
                return self.resolve(self.ref(d["body"],()),kind,rows,depth+1,trace,allow_choice)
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

    def args_of(self,node,name,count):
        head,args=self.split(node)
        if head.get("kind")=="const" and head["name"]==name and len(args)==count:
            return args
        return None

    def literal(self,node,ty):
        """Exact standard numerals only, without narrowing or wrapping an offset."""
        args=self.args_of(node,"OfNat.ofNat",3)
        if not args or not self.constant(args[0],ty):return None
        n=self.node(args[1])
        instance="instOfNatNat" if ty=="Nat" else "UInt64.instOfNat"
        if n["kind"]!="nat" or self.args_of(args[2],instance,1)!=[args[1]]:return None
        v=n["value"]
        if not isinstance(v,str) or not v.isascii() or not v.isdecimal() or len(v)>20:return None
        return int(v) if int(v)<2**64 else None

    def arithmetic(self,ref,op,ty):
        args=self.args_of(ref["node"],"H"+op+".h"+op,6)
        if not args or not all(self.constant(i,ty) for i in args[:3]):return None
        inst=self.args_of(args[3],"instH"+op,2)
        if not inst or not self.constant(inst[0],ty) or not self.constant(inst[1],"inst"+op+"UInt64"):
            return None
        return self.ref(args[4],ref["environment"]),args[5]

    def instruction_cursor(self,row,bindings,counts):
        args=row["args"]
        if len(args)!=2 or not self.constant(row["result_type"],"LeanSVM.Ptr"):return False
        cursor=self.cursor(args[0],bindings)
        diff=self.arithmetic(args[1],"Sub","UInt64")
        if cursor is None or not diff or self.variable(diff[0]) not in counts:return False
        size=self.args_of(diff[1],"UInt64.ofNat",1)
        if not size:return False
        n=self.node(size[0])
        if n["kind"]=="const":
            decl=self.declarations.get(n["name"])
            if not decl or decl["body"] is None or not self.constant(decl["type"],"Nat"):return False
            size=[decl["body"]]
        return self.literal(size[0],"Nat")==cursor[0]

    def load_coordinates(self,rows,wanted):
        """Retain locations at load time. Do not guess from field names or CPI roles."""
        bindings={}; checked={}; counts=set(); lengths=set(); result={}
        previous=None
        for row in rows.values():
            op=row.get("callee");args=row.get("args",[]);ident=row["id"]
            ty=row["result_type"]
            if op=="LeanSVM.Input.numAccounts" and len(args)==1 and self.constant(ty,"UInt64"):
                if self.variable(args[0])=="input":counts.add(ident)
            elif op==NONDUP and len(args)==2 and self.constant(ty,"Unit"):
                cursor=self.cursor(args[0],bindings)
                if cursor is not None:checked[cursor]=ident
            elif op==NEXT and len(args)==1 and self.constant(ty,"LeanSVM.Ptr"):
                cursor=self.cursor(args[0],bindings)
                if cursor is not None and previous and checked.get(cursor)==previous and cursor[0]<255:
                    bindings[ident]=(cursor[0]+1,(*cursor[1],ident))
            elif op=="LeanSVM.Input.skipAccounts" and self.instruction_cursor(row,bindings,counts):
                lengths.add(ident)
            elif ident in wanted and op in ("LeanSVM.loadU8","LeanSVM.loadU32","LeanSVM.loadU64") and len(args)==2:
                bits=int(op.removeprefix("LeanSVM.loadU"))
                offset=self.literal(args[1]["node"],"UInt64")
                if self.constant(ty,f"UInt{bits}") and offset is not None and offset+bits//8<=2**64:
                    data=self.argument(args[0],"LeanSVM.AccountView.dataPtr")
                    location=self.checked(data,bindings,checked) if data is not None else None
                    adjusted=self.arithmetic(args[0],"Add","LeanSVM.Ptr")
                    if location is not None:
                        result[ident]=dict(kind="account-data",offset=offset,width=bits//8,**location)
                    elif (adjusted and self.variable(adjusted[0]) in lengths
                          and self.literal(adjusted[1],"LeanSVM.Ptr")==8):
                        result[ident]=dict(kind="instruction-data",offset=offset,width=bits//8)
            previous=ident
        return result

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
                wanted={leaf["value"] for o in origins if o["origin"] is not None
                        for leaf in scalar_leaves(o["origin"]) if leaf["kind"]=="ssa"}
                loads=self.load_coordinates(rows,wanted)
                complete=contract["scalar_origins"]["status"]=="resolved" and wanted==loads.keys()
                contract["scalar_loads"]={"status":"conditional" if complete else "unresolved",
                    "locations":loads,"machine_certified":False,
                    "assumptions":["valid loader and account count","readable instruction and account fields",
                        "values sampled at the original load before intervening writes"]}
            rows[row["id"]]=row

def bind_scalar_origins(graph,sidecar,entry):
    contracts={c["operation"]:c for c in entry["cpi_contracts"]}
    KernelValues(graph,sidecar).walk(entry["steps"],contracts)
    return entry


def scalar_leaves(origin):
    if origin["kind"]=="select-eq":
        return [origin[k] for k in ("lhs","rhs","then","otherwise")]
    return [origin]


def emit_from_loads(contract,roles):
    """Build a CPI fragment for a snapshot taken at the source loads.

    The caller supplies account roles and privileges. Returned field lists
    use exact byte offsets in that snapshot. This does not move a read past
    a write, infer access permissions, or generate the surrounding handler.
    """
    plan=contract.get("scalar_loads",{})
    require(plan.get("status")=="conditional","unresolved scalar loads")
    grouped={}
    for value,location in plan["locations"].items():
        space=location["kind"]
        require(space in ("instruction-data","account-data"),"unsupported load coordinate")
        key=location["account_index"] if space=="account-data" else None
        if space=="account-data":
            require(type(key) is int and key in roles,"missing loaded account")
        offset,width=location["offset"],location["width"]
        require(type(offset) is int and offset>=0 and type(width) is int and width in (1,4,8),
                "invalid scalar location")
        grouped.setdefault(key,[]).append((offset,width,value))
    variables={};layouts={}
    for index,items in grouped.items():
        cursor=0;fields=[]
        for offset,width,value in sorted(items):
            require(offset>=cursor,"overlapping scalar loads")
            if index is None:
                # Packed instruction with optional one-byte discriminator.
                if cursor==0 and offset==1:fields.append("ix0:u8")
                else:require(cursor==offset,"unsupported instruction padding")
                name=f"ix{offset}";expr=name
            else:
                if cursor!=offset:fields.append(f"gap{cursor}:opaque{offset-cursor}")
                name=f"at{offset}";expr=f"{roles[index]}.{name}"
            fields.append(f"{name}:u{width*8}")
            variables[value]=(expr,f"UInt{width*8}")
            cursor=offset+width
        layouts[index]=" ".join(fields)
    return layouts,emit_from_ssa(contract,roles,variables)


def emit_from_ssa(contract,roles,variables):
    """Translate a transaction CPI using declared typed SSA variables.

    Binding a variable does not implement its defining account load.
    Missing typed coordinates or unsupported signer seed shapes fail closed.
    """
    from kernel_cpi import emit_positional_invoke
    info=contract.get("scalar_origins",{})
    require(info.get("status")=="resolved","unresolved scalar producers")
    mapped=[]
    prelude=[]
    used=set(roles.values())|{name.split(".",1)[0] for name,_ in variables.values()}
    def leaf(o,ty):
        require(o["type"]==ty,"scalar origin type mismatch")
        if o["kind"]=="literal":
            require(type(o["value"]) is int and 0<=o["value"]<2**int(ty[4:]),"invalid scalar literal")
            return str(o["value"])
        require(o["kind"]=="ssa","unsupported scalar producer")
        pair=variables.get(o["value"])
        require(pair is not None and pair[1]==ty,"missing typed SSA variable")
        require(isinstance(pair[0],str) and re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?",pair[0]),"invalid SSA name")
        return pair[0]
    for row in info["operands"]:
        item=contract[row["section"]][row["operand"]]
        origin=row["origin"]
        ty=TYPES[item["kind"]]
        if origin["kind"]=="select-eq":
            require(origin["type"]==ty and row["section"]=="payload","unsupported scalar choice")
            lhs,rhs,yes,no=[leaf(o,ty) for o in scalar_leaves(origin)]
            i=0
            while f"port_choice{i}" in used:i+=1
            v=f"port_choice{i}"
            used.add(v)
            prelude.extend([f"var {v}:u{ty[4:]} = {no}",f"if {lhs} == {rhs}",f"    {v} = {yes}","end"])
        else:
            v=leaf(origin,ty)
        mapped.append((item["ref"],item["kind"],v))
    def bind(ref,kind):
        values={v for r,k,v in mapped if r==ref and k==kind}
        require(len(values)<=1,"ambiguous scalar value")
        return next(iter(values)) if values else None
    emit=emit_signed_positions if contract["signer_seeds"] else emit_positional_invoke
    return "\n".join([*prelude,emit(contract,roles,bind)])


def emit_signed_positions(contract,roles,bind):
    """Use the existing Rootbit sign_with form for an explicit PDA role.

    Supports one repeated writable source/authority, a little-endian
    constant word seed expressible as UTF-8, one account-key seed, and
    one explicit byte bump bound to a declared owned u8 account field. All positional and scalar coordinates come
    from the source descriptions. It is not a PDA or CPI theorem.
    """
    import json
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
