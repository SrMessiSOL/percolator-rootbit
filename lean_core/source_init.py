"""Conditional InitDex source obligations for Lean Core 521fd3c, selector 0.

Assume the checked fixed-account ABI and canonical PDA primitive, a successful
clock and rent syscall, sufficient compute, executable pinned System and SPL
programs, non-executable payer and vault, and an unsigned vault. The existing
DEX and mint are funded, the mint is non-native, and SPL accepts the format
of an otherwise ready classic mint. These last preconditions are assumptions,
not guards inferred from create_pda. The rent and vault effects below use an
explicit contract for System and SPL on success. This does not prove deployed
program semantics, a native-mint refusal, ELF equivalence, error ordering,
transaction-level rent or rollback, or the whole-history backing theorem.
"""
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

import z3 as z

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from source_market import CheckedSource, ID, fits, prove, require

CLASSIC="TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
SYSTEM="11111111111111111111111111111111"
NATIVE="So11111111111111111111111111111111111111112"
ROLES=("dex","payer","mint","vault","classic","system")


def key(text):
    from solders.pubkey import Pubkey
    return int.from_bytes(bytes(Pubkey.from_string(text)),"little")


class Creation(CheckedSource):
    """Read physical storage slices and operations from the CLI source.

    Sizes, roles, permissions, literals, seeds, stores, the creation request
    and event are read independently of the Lean importer.
    """
    def __init__(self,source):
        from rb import ir
        require(ir.encode_typed(source)[0],"missing typed IR")
        lines=[s for line in source.splitlines() if (s:=line.split("#",1)[0].strip())]
        require(re.fullmatch("program "+ID,lines[0]) and lines[1]=="checked integers"
                and lines[2]=="input tag:u8 allow_freeze:u8","initializer ABI")
        self.env,self.ix,self.refs,self.regions={},{},{},{}
        self.domain,self.constraints,self.roles=[],[],[]
        self.meta,self.before,self.written={},{},set()
        self.path=z.BoolVal(True)
        self.clock=self.symbol("clock",8)
        self.program=self.symbol("program",32)
        self.argc=self.symbol("account_count",8)
        self.nbytes=self.symbol("instruction_size",8)
        self.bump=self.symbol("canonical_bump",1)
        self.canonical=self.symbol("canonical_address",32)
        self.rate=self.symbol("lamports_per_byte_year",8)
        self.factor=self.symbol("threshold",8)
        self.domain.extend([self.rate>0,self.rate<=2**39,z.Or(self.factor==1,self.factor==2),
                            self.program!=key(CLASSIC)])
        for role in ROLES:
            self.meta[role]={label:self.symbol(role+"."+label,width)
                             for label,width in (("key",32),("owner",32),("size",8),("lamports",8))}
            for flag in ("mut","signer"):
                self.meta[role][flag]=z.Bool(role+"."+flag)
        self.domain.extend([self.meta["mint"]["lamports"]>0,self.meta["dex"]["lamports"]>0,
                            self.meta["mint"]["key"]!=key(NATIVE),z.Not(self.meta["vault"]["signer"])])
        self.guard(self.nbytes==self.record("",lines[2].split()[1:]))
        self.guard(self.argc==len(ROLES))
        self.guard(z.Distinct(*(self.meta[r]["key"] for r in ROLES)))
        for line in lines[3:7]:
            decl,role,*fields=line.split()
            require(decl=="account" and role in ROLES,line)
            flags=[]
            while fields and ":" not in fields[0]:
                flags.append(fields.pop(0))
            require(set(flags)<={"mut","signer","owned"} and len(flags)==len(set(flags)),line)
            for flag in flags:
                self.guard(self.meta[role]["owner"]==self.program if flag=="owned" else self.meta[role][flag])
            size=self.record(role,fields)
            if size:
                self.guard(self.meta[role]["size"]==size)
            self.roles.append((role,tuple(flags),size))
        require(tuple(r for r,_,_ in self.roles)==ROLES[:4],"account order")
        for line,role,target in zip(lines[7:9],ROLES[4:],(CLASSIC,SYSTEM),strict=True):
            require(line==f'callee {role} "{target}"',"unpinned program or wrong position")
            self.guard(self.meta[role]["key"]==key(target))
        pda=re.fullmatch(fr'pda ({ID}) = \["(\w+)", ({ID})\.key\]',lines[9])
        require(pda,"unsupported address recipe")
        self.pda,self.prefix,self.seed=pda.groups()
        self.guard(self.meta[self.pda]["key"]==self.canonical)
        self.after=self.before.copy()
        branch=False
        for line in lines[10:-3]:
            if line.startswith("if "):
                require(not branch,"nested condition")
                branch=True
                self.path=self.expr(line[3:])
                require(z.is_bool(self.path),line)
            elif line=="end":
                require(branch,"unexpected end")
                branch=False
                self.path=z.BoolVal(True)
            elif m:=re.fullmatch(r"require (.+) else \d+",line):
                self.guard(self.expr(m[1]))
            elif m:=re.fullmatch(fr"let ({ID}):u64 = (.+)",line):
                require(not branch and m[1] not in self.env,line)
                value=self.expr(m[2])
                self.guard(fits(value,8))
                self.env[m[1]]=value
            elif m:=re.fullmatch(fr"({ID}\.{ID}) = (.+)",line):
                require(not branch,"conditional store")
                self.store(self.refs[m[1]],self.expr(m[2]))
            else:
                raise ValueError("unsupported initializer statement "+line)
        create=re.fullmatch(r"create_pda\(([^)]+)\)",lines[-3])
        log=re.fullmatch(r"log64\((.+)\)",lines[-2])
        require(not branch and create and log and lines[-1]=="accept","initializer exit")
        self.call=tuple(a.strip() for a in create[1].split(","))
        require(len(self.call)==6 and all(name in ROLES for name in self.call),"invalid creation operands")
        self.event=tuple(self.expr(x.strip()) for x in log[1].split(","))
        require(len(self.event)==5,"event arity")
        for word in self.event:
            self.guard(fits(word,8))
        self.creation_contract()
        self.ok=z.And(*self.constraints)

    def read(self,node):
        if isinstance(node,ast.Call):
            require(isinstance(node.func,ast.Name) and not node.keywords,"unexpected callee")
            if node.func.id=="bump_of":
                require(len(node.args)==1 and isinstance(node.args[0],ast.Name)
                        and node.args[0].id==self.pda,"bump origin")
                return self.bump
            require(node.func.id=="clock_slot","unknown initializer primitive")
        return super().read(node)

    def creation_contract(self):
        """Assumed classic create_pda contract, applied to its actual operands.

        System transfers the deficit only when positive, allocates 165 bytes
        and assigns to the token program. InitializeAccount3 uses mint and
        authority operands from the request. No fee or runtime cleanup here.
        """
        payer,vault,system,token,mint,authority=(self.meta[r] for r in self.call)
        self.guard(mint["owner"]==token["key"])
        self.guard(vault["size"]==0)
        self.guard(vault["owner"]==system["key"])
        rate=z.If(self.factor==1,self.rate,self.rate+self.rate)
        self.rent=rate*(128+165)
        self.guard(fits(self.rent,8))
        transfer=vault["lamports"]<self.rent
        self.debit=z.If(transfer,self.rent-vault["lamports"],0)
        self.guard(z.Implies(transfer,z.And(payer["owner"]==system["key"],payer["size"]==0,
                                          payer["lamports"]>=self.debit)))
        self.cash=payer["lamports"]-self.debit
        self.balance=vault["lamports"]+self.debit
        self.guard(fits(self.cash,8))
        self.guard(fits(self.balance,8))
        self.owner=token["key"]
        # Entire new 165-byte account. Zero-filled regions include delegate,
        # native option, delegated amount and close authority.
        self.account={(0,32):mint["key"],(32,32):authority["key"],(64,8):0,
                      (72,36):0,(108,1):1,(109,12):0,(121,8):0,(129,36):0}


def promises(p):
    """State Audit/InitDex.Call.Allowed independently by account and wire offset."""
    dex,payer,mint,vault,token,system=(p.meta[name] for name in ROLES)
    consent=p.ix[1,1]
    minimum=z.If(p.factor==2,586*p.rate,293*p.rate)
    missing=minimum-vault["lamports"]
    due=z.If(missing>0,missing,0)
    can_pay=z.And(payer["mut"],payer["signer"],z.Or(due==0,z.And(
        payer["owner"]==0,payer["size"]==0,payer["lamports"]>=due)))
    money=z.And(mint["lamports"]>0,mint["size"]==82,mint["owner"]==key(CLASSIC),
                mint["key"]!=key(NATIVE),p.before["mint",45,1]==1)
    blank=z.And(dex["mut"],dex["signer"],dex["owner"]==p.program,dex["lamports"]>0,
                dex["size"]==80,p.before["dex",0,4]==0)
    allowed=z.And(p.argc==6,p.nbytes==2,p.ix[0,1]==0,
                  *(p.meta[a]["key"]!=p.meta[b]["key"] for i,a in enumerate(ROLES) for b in ROLES[:i]),
                  can_pay,blank,money,token["key"]==key(CLASSIC),system["key"]==0,
                  consent<=1,z.Implies(consent==0,p.before["mint",46,4]==0),
                  vault["mut"],vault["size"]==0,vault["owner"]==0,vault["key"]==p.canonical)
    # The address primitive is abstract. Check its seed arguments first,
    # before identifying its canonical output and bump with the audit values.
    address=z.And(p.pda=="vault",p.prefix.encode("ascii")==b"dvlt",p.meta[p.seed]["key"]==dex["key"])
    request=z.And(*(p.meta[role]["key"]==account["key"]
                    for role,account in zip(p.call,(payer,vault,system,token,mint,vault),strict=True)))
    expected={("dex",0,4):int.from_bytes(b"PDEX","little"),("dex",4,1):p.bump,
              ("dex",5,1):p.before["mint",44,1],("dex",6,1):consent,("dex",7,1):0,
              ("dex",8,32):mint["key"],("dex",40,32):vault["key"],("dex",72,8):1}
    state=z.And(*(p.after[loc]==val for loc,val in expected.items()))
    frame=z.And(p.written==set(expected),*(v==p.before[k] for k,v in p.after.items() if k not in expected))
    event=z.And(*(a==b for a,b in zip(p.event,(0,p.clock,0,0,0),strict=True)))
    rent=z.And(p.debit==due,p.cash+due==payer["lamports"],
               p.balance==z.If(missing>0,minimum,vault["lamports"]),
               p.balance+p.cash==payer["lamports"]+vault["lamports"],p.balance>=minimum)
    # Compare every byte of the contracted initialization with a separately
    # stated vault format, including the account authority and executable owner.
    end=0
    checks=[p.owner==key(CLASSIC)]
    for (at,n),value in sorted(p.account.items()):
        require(at==end and n>0,"token layout gap")
        end+=n
        if at in (0,32):
            checks.extend([n==32,value==(mint["key"] if at==0 else vault["key"])])
        elif at==108:
            checks.extend([n==1,value==1])
        else:
            checks.extend([not at<=108<end,value==0])
    require(end==165,"token record size")
    return allowed,dict(AddressOperands=address,CreationRequest=request,ExactlyThisDex=state,
                        DirectWriteFrame=frame,Event=event,ConditionalRentAndConservation=rent,
                        ConditionalEmptyVault=z.And(*checks))


def witness(label,*claims):
    solver=z.SolverFor("QF_LIA")
    solver.set(timeout=10000)
    solver.add(*claims)
    require(solver.check()==z.sat,"missing model witness "+label)
    print(label,flush=True)


def verify(source):
    p=Creation(source)
    domain=z.And(*p.domain)
    allowed,effects=promises(p)
    # Validate PDA provenance and all CPI operands independently of success.
    # Key values are distinct under the fixed ABI, even for failed creations.
    unique=z.Distinct(*(p.meta[name]["key"] for name in ROLES))
    for label in ("AddressOperands","CreationRequest"):
        prove("InitDex "+label,z.And(domain,unique),effects[label])
    prove("InitDex OnlyIf under external contract",z.And(domain,p.ok),allowed)
    prove("InitDex Works under external contract",z.And(domain,allowed),p.ok)
    for label,goal in effects.items():
        if label not in ("AddressOperands","CreationRequest"):
            prove("InitDex "+label,z.And(domain,p.ok),goal)

    cash=p.meta["payer"]["lamports"]
    held=p.meta["vault"]["lamports"]
    freeze=p.before["mint",46,4]
    flag=p.ix[1,1]
    for name,case,ok in [
        ("unfunded vault, payer spends last lamport",z.And(held==0,cash==p.rent,flag==0),True),
        ("partial prefund and freeze opt-in",z.And(held==p.rent-1,cash==1,flag==1,freeze==1),True),
        ("full prefund and no transfer",z.And(held==p.rent,cash==0,p.meta["payer"]["size"]>0),True),
        ("excess vault funding retained",z.And(held==p.rent+1,p.balance==held),True),
        ("payer short by one",z.And(held==0,cash==p.rent-1),False),
        ("missing freeze opt-in",z.And(freeze==1,flag==0),False),
    ]:
        # For negative controls hold every unrelated admission condition
        # valid by requiring a successful one-field repair.
        repair=z.BoolVal(True)
        if not ok:
            replacement=(cash,p.rent) if name=="payer short by one" else (flag,z.IntVal(1))
            repair=z.substitute(allowed,replacement)
        witness("InitDex WITNESS "+name,domain,case,allowed==ok,p.ok==ok,repair)

    controls=[
        ("OnlyIf","allow_freeze <= 1","allow_freeze <= 2"),
        ("OnlyIf","mint.freeze_tag == 0","mint.freeze_tag == 1"),
        ("Works","allow_freeze <= 1","allow_freeze < 1"),
        ("ExactlyThisDex","dex.decimals = mint.decimals","dex.decimals = mint.ready"),
        ("ExactlyThisDex","dex.serial = 1","dex.serial = 2"),
        ("ExactlyThisDex","dex.vault_address = vault.key","dex.vault_address = mint.key"),
        ("AddressOperands",'["dvlt", dex.key]','["dvlt", payer.key]'),
        ("CreationRequest",", classic, mint, vault)",", classic, mint, payer)"),
        ("ConditionalEmptyVault",", classic, mint, vault)",", classic, mint, dex)"),
        ("Event","log64(0, slot, 0, 0, 0)","log64(0, slot, 1, 0, 0)")]
    for label,before,after in controls:
        require(source.count(before)==1,before)
        other=Creation(source.replace(before,after))
        permitted,claims=promises(other)
        if label=="OnlyIf":
            diff=z.And(other.ok,z.Not(permitted))
        elif label=="Works":
            diff=z.And(permitted,z.Not(other.ok))
        elif label in ("AddressOperands","CreationRequest"):
            diff=z.And(z.Distinct(*(m["key"] for m in other.meta.values())),z.Not(claims[label]))
        else:
            diff=z.And(other.ok,permitted,z.Not(claims[label]))
        witness("InitDex MUTATION REJECTED "+label+" "+before,z.And(*other.domain),diff)
    return dict(source_obligations=["OnlyIf","Works",*effects],model_witnesses=6,mutations_rejected=len(controls))


def main(project):
    require(__debug__,"assertions required")
    compiler=Path(os.environ.get("ROOTBIT_HOME",HERE.parents[1]/"rootbit")).resolve()
    sys.path.insert(0,str(compiler))
    import rb
    require(compiler in Path(rb.__file__).resolve().parents,"unexpected compiler")
    project=project.resolve()
    row=json.loads((project/"inventory.json").read_text())["selectors"]["0"]
    path=(project/row["output"]).resolve()
    require(row["generated"] and path.parent==project,"missing generated initializer")
    raw=path.read_bytes()
    require(sha256(raw).hexdigest()==row["source_sha256"],"source digest mismatch")
    print("InitDex CLI source",row["source_sha256"],flush=True)
    result=verify(raw.decode("utf8"))
    result.update(selector=0,source_sha256=row["source_sha256"],scope=__doc__,
                  full_elf_semantics_certified=False,native_mint_refusal_proved=False)
    (project.parent/"init-source.json").write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    main(Path(sys.argv[1]))
