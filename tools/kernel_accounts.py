"""Conditional positional provenance of LeanSVM account cursors.

Recognizes only exact LeanSVM API constants and their de Bruijn bindings.
This describes the loader record positions reached by the source sequence;
it does not prove the layout, count, CPI privileges or callee effects.
"""
from kernel_word import KernelWord

FIRST="LeanSVM.Input.firstAccount"
NEXT="LeanSVM.AccountView.nextCursor"
NONDUP="LeanSVM.AccountView.requireNonDup"
KEY="LeanSVM.AccountView.keyPtr"

class AccountOrigins(KernelWord):
    def variable(self,ref):
        n=self.node(ref["node"])
        if n["kind"]!="bvar":return None
        i=n["index"]
        env=ref["environment"]
        return env[i] if type(i) is int and 0<=i<len(env) else None

    def argument(self,ref,name):
        h,args=self.split(ref["node"])
        if h.get("kind")=="const" and h.get("name")==name and len(args)==1:
            return {"node":args[0],"environment":ref["environment"]}
        return None

    def cursor(self,ref,bindings):
        var=self.variable(ref)
        if var in bindings:return bindings[var]
        inner=self.argument(ref,FIRST)
        if inner is not None and self.variable(inner)=="input":
            return (0,())
        return None

    def checked(self,ref,bindings,checked):
        value=self.cursor(ref,bindings)
        if value is None or value not in checked:return None
        return {"account_index":value[0],"cursor_steps":list(value[1]),
                "nonduplicate_check":checked[value]}

    def describe(self,contract,bindings,checked):
        program=self.checked(contract["program"],bindings,checked)
        metas=[self.checked(m["account"],bindings,checked) for m in contract["metas"]]
        keys=[]
        for section in ("payload","signer_seeds"):
            for i,p in enumerate(contract[section]):
                if p["kind"] not in ("pubkey_ptr","key_ptr_32"):continue
                inner=self.argument(p["ref"],KEY)
                keys.append({"section":section,"operand":i,
                             "origin":None if inner is None else self.checked(inner,bindings,checked)})
        complete=program is not None and all(m is not None for m in metas) and all(k["origin"] is not None for k in keys)
        # Repeated CPI roles are intentional ordered occurrences, not
        # distinct loader accounts. Preserve them, including PDA authority.
        repeats=[]
        for i,meta in enumerate(metas):
            if meta is not None:
                prior=[j for j in range(i) if metas[j] is not None and metas[j]["account_index"]==meta["account_index"]]
                if prior:repeats.append({"role":i,"same_as":prior[0]})
        return {"status":"conditional" if complete else "unresolved",
                "program":program,"metas":metas,"key_pointers":keys,
                "repeated_meta_roles":repeats,
                "assumptions":["valid serialized loader records","sufficient account count",
                               "unchanged loader layout during cursor traversal"],
                "machine_certified":False}

    def walk(self,steps,contracts,bindings=None,checked=None):
        bindings=dict(bindings or {})
        checked=dict(checked or {})
        previous=None
        for row in steps:
            name=row.get("callee")
            args=row.get("args",[])
            ident=row["id"]
            if row["kind"]=="branch":
                y=self.walk(row["then"]["steps"],contracts,bindings,checked)
                n=self.walk(row["otherwise"]["steps"],contracts,bindings,checked)
                # Only exactly identical evidence in both arms survives.
                checked={k:v for k,v in y.items() if n.get(k)==v}
            elif name==NONDUP and len(args)==2 and self.constant(row["result_type"],"Unit"):
                value=self.cursor(args[0],bindings)
                if value is not None:checked[value]=ident
            elif name==NEXT and len(args)==1 and self.constant(row["result_type"],"LeanSVM.Ptr"):
                value=self.cursor(args[0],bindings)
                # The preceding operation must check this very cursor.
                # No unknown intervening call is allowed in the scan pair.
                if value is not None and previous is not None and checked.get(value)==previous and value[0]<255:
                    bindings[ident]=(value[0]+1,(*value[1],ident))
            elif row["kind"]=="cpi-call" and ident in contracts:
                contracts[ident]["account_origins"]=self.describe(contracts[ident],bindings,checked)
            previous=ident
        return checked

def bind_account_origins(graph,entry):
    contracts={c["operation"]:c for c in entry["cpi_contracts"]}
    AccountOrigins(graph).walk(entry["steps"],contracts)
    return entry
