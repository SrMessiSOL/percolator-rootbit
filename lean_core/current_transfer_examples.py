"""Nine non-vacuity witnesses at the pinned decoded handlers.

Mirror PayInExample, PotPayoutExample and WithdrawExample with the keys
from Core.Abi.Fixtures. Bind every decoded lane, every token balance,
the explicit amount (including the zero reward request) and all eight
withdrawal slots. Compare the signed and unsigned executions of Shown
by varying only the external signer set. Withdraw.Examples only asks
for the two successes. Check payloads before applying ordinary SPL
semantics. These are examples, not an execution proof about Solana.
"""
from hashlib import sha256
import json
import re

import z3 as z
from rb.language import address

from backing_invariants import MAX, prove, require
from current_core import CURRENT_COMPILER, UPSTREAM, original, pin, verify_image
from rootbit_observations import observations
from source_credit import Credit, SPL, TARGET, promises
from source_lookup import parse
from source_payout import POTS, Payout, specification


def u64(n):
    return n.to_bytes(8,"little")


def word(data,at=0,size=None):
    if size is None:
        size = len(data)-at
    require(0<=at and at+size<=len(data),"truncated example lane")
    return int.from_bytes(data[at:at+size],"little")


def examples(lean):
    paths = ["Abi/Fixtures","Proofs/PayInExample","Proofs/PotPayoutExample","Proofs/WithdrawExample"]
    pin(lean,UPSTREAM)
    files = {name:original(lean,"Percolator/Core/"+name+".lean").encode() for name in paths}
    src = files["Abi/Fixtures"].decode()
    keys = {}
    for role,field in (("pid","VaultPid"),("vault","VaultKey"),("dex","DexKey"),("owner","WOwnerKey"),
                       ("destination","WDestKey"),("mint","WMintKey"),("portfolio","WPflKey"),
                       ("market","WMktKey")):
        match = re.search(r"abbrev abi"+field+r" : Pubkey :=\s*⟨([^⟩]+)⟩",src)
        require(match,"missing fixture key "+field)
        keys[role] = b"".join(u64(int(v.strip(),0)) for v in match[1].split(","))
    keys["token"] = address(SPL)
    require(len(set(keys.values()))==len(keys) and all(len(k)==32 for k in keys.values()),
            "example roles must be distinct")
    seed = b"dvlt"+keys["dex"]+bytes([255])+keys["pid"]+b"ProgramDerivedAddress"
    require(sha256(seed).digest()==keys["vault"],"fixture vault derivation")
    for path in paths[1:]:
        raw = files[path]
        require(b"40_000" in raw and b"FundedTransfer" in raw,"payment example "+path)
        if path!="Proofs/PayInExample":
            require(b"ed25519IsOffCurve abiVaultKey = true by decide +kernel" in raw,
                    "fixture PDA premise "+path)
    require("openVaultAcct : ChainAcct := mkTokAcct abiVaultKey abiVaultKey 1_000_000" in src
            and "openDestAcct : ChainAcct := mkTokAcct abiWDestKey abiWOwnerKey 0" in src,
            "open token accounts")
    return keys,{k:sha256(raw).hexdigest() for k,raw in files.items()}


def records(k,opened):
    dex = b"PDEX"+bytes([255,6,0,0])+k["mint"]+k["vault"]+bytes(8)
    pfl = bytearray(904)
    pfl[:112] = b"PFLO"+bytes(4)+k["dex"]+k["owner"]+bytes(32)+u64(300000)
    market = bytearray(472)
    market[:48] = b"MKTP"+bytes(12)+k["dex"]
    if opened:
        pfl[112:136] = u64(280000)*2+u64(500000)
        pfl[136:232] = (bytes([1,1])+bytes(14)+k["market"]+u64(1000000)*2+
                        u64(0)+u64(280000)+u64(500000)+u64(280000))
        market[208:224] = u64(5000)+u64(2800)
        market[264:272] = u64(100)
        market[280:360] = u64(1000000)+u64(1)+u64(1<<62)+u64(1000000)*6+u64(2)
    else:
        market[80:176] = k["owner"]*3
        market[368:376] = u64(500000)
        market[392:408] = u64(500000)*2
    market[448:456] = u64(1<<62)
    require(len(pfl)==904 and len(market)==472 and len(dex)==80,"example sizes")
    return dict(portfolio=bytes(pfl),market=bytes(market),dex=dex)


def tokens(k,incoming,qty):
    # Abi.mkTokAcct, ordinary SPL Token. Both accounts have one lamport.
    def account(owner,balance):
        data = k["mint"]+owner+u64(balance)+bytes(36)+bytes([1])+bytes(56)
        return k["token"],1,data
    vault = account(k["vault"],1000000)
    other = account(k["owner"],500000 if incoming else 0)
    mint = k["token"],1,bytes(44)+bytes([6,1])+bytes(36)
    source,destination = (other,vault) if incoming else (vault,other)
    for program,rent,data in (source,destination):
        require(program==address(SPL) and rent>0 and len(data)==165 and data[:32]==k["mint"]
                and data[108]==1 and word(data,109,4)==0,"initialized, unfrozen, non-native SPL")
    auth = k["owner"] if incoming else k["vault"]
    require(source[2][32:64]==auth and word(source[2],72,4)==0,"owner, no delegate")
    require(mint[0]==address(SPL) and mint[1]>0 and len(mint[2])==82 and
            mint[2][44:46]==bytes([6,1]),"initialized mint and decimals")
    sent,received = (word(row[2],64,8) for row in (source,destination))
    require(0<qty<=sent and received+qty<=MAX,"funded TransferChecked")
    return sent,received


def scan(p,leg,data,k,opened):
    # Bind the lookup to the actual trailing market and the portfolio
    # row used in this iteration. At most one such account was passed.
    checks,oks = [],[]
    for j in range(8):
        base = 136+j*96
        row = data["portfolio"][base:base+96]
        found = opened and row[16:48]==k["market"]
        m = data["market"] if found else bytes(472)
        one = int(found)
        values = [(v,z.IntVal(word(row,n,1 if n<2 else 8))) for n,v in leg.row.items()]
        values.extend((v,z.IntVal(word(m,n,4 if n==0 else 1 if n==4 else 8)))
                      for n,v in leg.m.items())
        values.extend([(leg.passed,z.BoolVal(found)),(leg.meta["found"]["lamports"],z.IntVal(one))])
        for var,value in zip((leg.cut,leg.value,leg.mm,leg.im),(1000000,1000000,280000,500000)):
            values.append((var,z.IntVal(one*value)))
        def use(expr):
            return z.simplify(z.substitute(expr,*values))
        oks.append(use(leg.ok))
        checks.extend([use(z.And(*leg.domain)),use(leg.active)==(opened and j==0),
                       use(leg.allowed)])
        # Every executed wide expression has its actual checked ceiling.
        for (active,x,y,den),out in zip(leg.ops,(leg.cut,leg.value,leg.mm,leg.value,leg.im),strict=True):
            d = z.IntVal(den) if isinstance(den,int) else den
            checks.append(use(z.Implies(active,z.And(d>0,x*y+d-1<2**128,
                                                      out==(x*y+d-1)/d))))
    checks.append(p.initial==(500000 if opened else 0))
    return z.And(*oks),z.And(*checks)


def case(project,source,k,tag,asked,opened=False):
    data = records(k,opened)
    incoming = tag in TARGET
    quantity = 500000 if tag==21 and asked==0 else asked
    sent,received = tokens(k,incoming,quantity)
    instruction = bytes([tag])+u64(asked)
    bind,claims = [],[]
    checked_rows = z.BoolVal(True)
    if incoming:
        p = Credit(source)
        allowed,effects = promises(p,tag,current=True)
        domain = z.And(*p.domain)
        role,offset,amount = "goal",TARGET[tag],p.payload[1]
        data["goal"] = data["portfolio" if tag==6 else "market"]
        bind.append(p.dex_len==len(data["dex"]))
        bind.extend(v==word(data["dex"],i,w) for (i,w),v in p.dex.items())
    elif tag==7:
        p,leg = parse(source,current=True,withdraw_all=True)
        domain,allowed,effects = z.And(*p.domain),p.allowed,p.effects
        role,offset,amount = "portfolio",104,p.qty
        bind.extend([p.clock==1,p.signed])
        checked_rows,row_claims = scan(p,leg,data,k,opened)
        claims.extend([p.basic,row_claims])
    else:
        p = Payout(source)
        domain,allowed,effects,_,resolved = specification(p,tag,full_buffer_if_uncleared=tag==25)
        role,offset,amount = "market",POTS[tag][1],p.payload[1]
        claims.append(resolved==quantity)
        # The fixture has no OI and zero front and minimum buffer rates.
        # Prove those exact products on all paths where they execute.
        for product,x,y,active in p.products:
            bind.append(product==0)
            claims.append(z.Implies(active,z.Or(x==0,y==0)))
    keys = {**k,"goal":k["portfolio" if tag==6 else "market"],
            "payer":k["owner"],"authority":k["owner"],"source":k["destination"]}
    for name,meta in p.meta.items():
        # Only the signing account is absent from the chain fixture.
        rent = int(name not in ("payer","authority","owner"))
        bind.extend([meta["key"]==word(keys[name]),meta["lamports"]==rent])
    bind.extend(v==word(instruction,i,w) for (i,w),v in p.ix.items())
    bind.extend(v==word(data[name],i,w) for (name,i,w),v in p.before.items())
    before,after = p.before[role,offset,8],p.after[role,offset,8]
    delta = after-before if incoming else before-after
    domain = z.And(domain,*bind)
    success = z.And(p.ok,checked_rows)
    label = f"Transfer example {tag} asked {asked} positions {int(opened)}"
    signed = lambda expr: z.substitute(expr,(p.signed,z.BoolVal(True)))
    prove(label+" signed",domain,signed(z.And(
          allowed,success,*effects.values(),*claims,amount==quantity,delta==quantity,
          amount<=sent,amount+received<=MAX)))
    if tag!=7:
        # No change of pid, instruction, account metas, contents or slot.
        # Only the payer/authority signature is removed.
        refused = z.substitute(success,(p.signed,z.BoolVal(False)))
        prove(label+" same request without signature",domain,z.And(
              z.Not(refused),success==p.signed,allowed==p.signed))
    proof = observations(project,"transfer_example",4,
        {"balances.key":p.meta[role]["key"],"balances.record":before,
         "balances.source":z.IntVal(sent),"balances.destination":z.IntVal(received),
         "balances.moved":z.IntVal(0),"opcode":p.ix[0,1],"asked":p.ix[1,8],
         "signature":z.If(p.signed,1,0),"incoming":z.IntVal(int(incoming))},
        {"balances.record":after,"balances.source":sent-amount,
         "balances.destination":received+amount,"balances.moved":amount},
        None,z.And(domain,p.signed),label,admission=(domain,success))
    record = dict(selector=tag,asked=asked,amount=quantity,ix=instruction.hex(),
                  signer=k["owner"].hex(),source_before=sent,source_after=sent-quantity,
                  destination_before=received,destination_after=received+quantity,
                  ordinary_spl=True,metas=7+int(opened),unsigned_checked=tag!=7)
    if tag==7:
        record.update(positions=int(opened),total_im=500000 if opened else 0)
    return proof,record


def verify(project,lean):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,
            "transfer example build")
    keys,fixtures = examples(lean)
    contracts,witnesses,hashes = [],[],{}
    for tag in (6,8,24,9,21,25,7):
        key = str(tag)
        row = rows[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and not row["linked_only"] and
                digest==row["source_sha256"]==build["bindings"][key]["source"],
                "transfer example source "+key)
        hashes[key] = digest
        requests = [(40000,False)]
        if tag==21:
            requests.append((0,False))
        if tag==7:
            requests.append((40000,True))
        for asked,opened in requests:
            proof,record = case(project,raw.decode("ascii"),keys,tag,asked,opened)
            contracts.append(proof)
            witnesses.append(record)
    require(len(witnesses)==9 and sum(r["unsigned_checked"] for r in witnesses)==7,
            "missing transfer cases")
    return dict(targets=["PayIn.PromisesNV","PotPayout.PromisesNV","Withdraw.Examples"],
        scope=__doc__,contracts=contracts,examples=witnesses,source_sha256=hashes,
        fixture_sha256=fixtures,vault=keys["vault"].hex(),formal_equivalence=False,
        assumptions=[
            "Decoded ABI and signer loader, writable flags, program ownership, local setup and normal market lookup",
            "Pinned fixture's off-curve proof in PotPayoutExample and WithdrawExample. PDA digest checked here",
            "Ordinary SPL TransferChecked semantics for initialized accounts of this mint with no delegate, freeze or native reserve",
            "No proof of the runtime, compiler, token program, external program invocation or chain reachability"])
