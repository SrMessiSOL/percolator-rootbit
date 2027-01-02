"""Typed LeanSVM CPI descriptors; no invocation is trusted by default.

A descriptor records the ordered roles and wire encoding required by the
pinned LeanSVM API. An earlier check of the same SSA account is a structural
obligation, not proof of the callee or of runtime privilege derivation.
"""
import re
from kernel_word import KernelWord,require

CHECK="LeanSVM.CPI.checkTokenProg"
TRANSFER="LeanSVM.CPI.tokenTransferChecked"
SIGNED="LeanSVM.CPI.tokenTransferCheckedSigned"
INIT="LeanSVM.CPI.tokenInitializeAccount3"
TOKEN="TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"

class CpiContracts(KernelWord):
    def handle(self, ref):
        n=self.node(ref["node"])
        require(n["kind"]=="bvar","unresolved CPI callee handle")
        i=n["index"]
        require(type(i) is int and 0<=i<len(ref["environment"]),"open CPI callee handle")
        return ref["environment"][i]

    def descriptor(self,row,checks):
        call=row["callee"]; args=row["args"]
        expected={TRANSFER:7,SIGNED:10,INIT:4}
        require(call in expected and len(args)==expected[call],"unexpected CPI signature")
        program=self.handle(args[0])
        require(program in checks,"CPI requires earlier check of same SSA callee")
        def meta(i,w,s):
            return {"account":args[i],"writable":w,"signer":s}
        seeds=[]
        if call==INIT:
            metas=[meta(1,True,"none"),meta(2,False,"none")]
            payload=[{"kind":"u8","literal":18},{"kind":"pubkey_ptr","ref":args[3]}]
        else:
            metas=[meta(1,True,"none"),meta(2,False,"none"),meta(3,True,"none"),
                   meta(4,False,"pda" if call==SIGNED else "transaction")]
            payload=[{"kind":"u8","literal":12},{"kind":"u64","ref":args[5]},
                     {"kind":"u8","ref":args[6]}]
            if call==SIGNED:
                seeds=[{"kind":"u32_le","ref":args[7]},{"kind":"key_ptr_32","ref":args[8]},
                       {"kind":"u8","ref":args[9]}]
        return {"source_call":call,"operation":row["id"],"expected_program":TOKEN,
                "program":args[0],"program_handle":program,"preceding_check":checks[program],
                "metas":metas,"payload":payload,"signer_seeds":seeds,
                "required_proofs":["callee_identity_at_invocation","runtime_privileges","argument_lowering",
                                   "callee_effect_and_rollback"],
                "machine_certified":False}

    def collect(self,steps,checks=None):
        checks=dict(checks or {})
        result=[]
        for row in steps:
            if row["kind"]=="branch":
                yes,y=self.collect(row["then"]["steps"],checks)
                no,n=self.collect(row["otherwise"]["steps"],checks)
                result.extend(yes);result.extend(no)
                # A check in only one arm is insufficient after the join.
                checks={k:v for k,v in y.items() if n.get(k)==v}
            elif row["kind"]=="cpi-check":
                require(row["callee"]==CHECK and len(row["args"])==1,"unexpected CPI check signature")
                checks[self.handle(row["args"][0])]=row["id"]
            elif row["kind"]=="cpi-call":
                result.append(self.descriptor(row,checks))
        return result,checks

def contracts(graph,entry):
    return CpiContracts(graph).collect(entry["steps"])[0]

def emit_transaction_invoke(contract,bind):
    """Generate ordinary Rootbit invoke for resolved transaction-signed/no-signer calls.

    A separate typed resolver must bind each reference to an account or scalar.
    This refuses signed PDA seeds, unresolved/mismatched operands, duplicates,
    and arbitrary free-form source. No source graph account binding is guessed.
    """
    require(contract["source_call"] in (TRANSFER,INIT) and not contract["signer_seeds"],
            "PDA seed lowering not implemented")
    def operand(ref,kind):
        value=bind(ref,kind)
        require(isinstance(value,str),"unresolved CPI operand")
        if kind=="account":
            require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",value),"expected resolved account role")
        elif kind=="pubkey_ptr":
            require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*\.[A-Za-z_][A-Za-z0-9_]*",value),
                    "expected resolved key field")
        else:
            require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?|[0-9]{1,20}",value),
                    "expected resolved scalar")
        return value
    program=operand(contract["program"],"account")
    metas=[];seen=set()
    for m in contract["metas"]:
        role=operand(m["account"],"account")
        require(role not in seen and role!=program,"unresolved duplicate CPI role")
        seen.add(role)
        require(m["signer"] in ("none","transaction"),"unresolved signer provenance")
        mode=("write_sign" if m["writable"] else "sign") if m["signer"]=="transaction" else ("write" if m["writable"] else "read")
        metas.append(f"{mode}({role})")
    data=[]
    for value in contract["payload"]:
        kind=value["kind"]
        expr=str(value["literal"]) if "literal" in value else operand(value["ref"],kind)
        data.append(f"{'pubkey' if kind=='pubkey_ptr' else kind}({expr})")
    return f"invoke({program}, ["+", ".join(metas)+"], ["+", ".join(data)+"])"


def emit_positional_invoke(contract, roles, scalar_bind=None):
    """Emit normal Rootbit invoke from conditional source account origins.

    roles maps *loader indices* to declared Rootbit account names. Scalar
    expressions must still come from a typed resolver, unless literal.
    This is not the generation of a complete handler or a proof of CPI.
    """
    origins=contract.get("account_origins",{})
    require(origins.get("status")=="conditional","unresolved loader positions")
    require(not contract["signer_seeds"],"PDA seed lowering not implemented")
    require(isinstance(roles,dict) and len(set(roles.values()))==len(roles),"ambiguous layout roles")
    def role(origin):
        require(origin is not None and origin["account_index"] in roles,"missing layout role")
        return roles[origin["account_index"]]
    bindings=[(contract["program"],"account",role(origins["program"]))]
    for meta,origin in zip(contract["metas"],origins["metas"],strict=True):
        bindings.append((meta["account"],"account",role(origin)))
    for key in origins["key_pointers"]:
        require(key["section"]=="payload","unsupported seed pointer")
        expr=contract["payload"][key["operand"]]
        bindings.append((expr["ref"],expr["kind"],role(key["origin"])+".key"))
    def bind(ref,kind):
        values={v for r,k,v in bindings if r==ref and k==kind}
        require(len(values)<=1,"ambiguous operand provenance")
        if values:return next(iter(values))
        if kind in ("u64","u8") and scalar_bind is not None:
            return scalar_bind(ref,kind)
        return None
    return emit_transaction_invoke(contract,bind)
