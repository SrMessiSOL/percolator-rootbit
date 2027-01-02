"""OnlyChanges, the unchanged headers and the fresh vault of Core.

Each primitive uses the footprint derived from typed Rootbit IR. For
classic Token and System take the standard successful-call model of
source_init and current_vault, including the transfer metas and no other
effects. Operate on decoded records with disjoint roles, ordered grouped
accesses and the pinned layout. OnlyDataChanges refers to metadata, not
to a restriction on which values the fields may take. Reached and the
runtime implementation are not proved here.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import prove, require, words
from current_signers import footprint
from current_trading import block
from rootbit_observations import observations
from source_init import Creation, promises
from source_offer import shape


# Direct stores followed by the external effect identified by footprint.
# On a walk the second key ranges over all supplied markets.
ROLES = {
    0: ("dex","payer","vault"),
    6: ("goal","source","vault"),
    7: ("portfolio","destination","vault"),
    8: ("goal","source","vault"),
    9: ("market","destination","vault"),
    10: ("portfolio","market","market"),
    12: ("portfolio","market","market"),
    15: ("taker","loser","market"),
    21: ("market","destination","vault"),
    24: ("goal","source","vault"),
    25: ("market","destination","vault"),
}


def initialize(project,source):
    p = Creation(source)
    allowed,effects = promises(p)
    v = p.meta["vault"]
    ok = z.And(*p.domain,p.ok)
    prove("InitDex fresh vault frame and Locked",ok,z.And(
          allowed,*effects.values(),p.owner!=p.program,p.account[32,32]==v["key"],
          p.account[72,36]==0,z.Not(v["signer"]),p.account[64,8]==0,
          p.meta["dex"]["lamports"]>0))
    # In StartsBacked there is no market or portfolio of this Dex.
    # The write set contains no new such record. Every additional key
    # therefore contributes zero to owedByAll, for any finite list.
    total = z.Int("covered_total")
    prove("InitDex no records base",z.And(ok,total==0),total<=p.account[64,8])
    market,portfolio = z.Bools("market_of portfolio_of")
    pots,balances = z.Ints("pots balances")
    owed = z.If(market,pots,z.If(portfolio,balances,0))
    prove("InitDex owedByAll cons",z.And(total==0,z.Not(market),z.Not(portfolio)),
          total+owed==0)
    zero = z.IntVal(0)
    initial = {"balances."+name:zero for name in ("authority","delegate_flag","units","owed")}
    return observations(project,"starts_locked",4,{"balances.key":v["key"],**initial},
            {"balances.authority":p.account[32,32],"balances.delegate_flag":z.IntVal(p.account[72,36]),
             "balances.units":z.IntVal(p.account[64,8]),"balances.owed":total},
            None,z.And(ok,total==0),"InitDex.VaultIsLocked and empty coverage")


def single_hit(source):
    # Low 16 bits of st_flags count the nonzero requests. The first
    # pass increments only the upper counters and the second pass
    # updates this low counter once per nonzero requested quantity.
    shape(15,source)
    lines = [s.strip() for s in source.splitlines()]
    require([s for s in lines if s.startswith(("var st_flags:","st_flags = ",
            "let arg4:","let step_carry_flags:","var finishstate11:"))]==[
            "var st_flags:u64 = 0","let arg4:u64 = st_flags","st_flags = fn2_calc178",
            "let step_carry_flags:u64 = step_fn2_calc757","st_flags = step_carry_flags",
            "var finishstate11:u64 = st_flags"],"takeover flags")
    require(lines[3727:3729]==["let finishcalc19:u64 = finishstate11 % 65536",
                               "require finishcalc19 == 1 else 35"],"single fill")
    # The carried state adds 65536 and optionally 2^32 in pass one.
    require(lines[765:781]==[
        "var fn2_calc176:u64 = 0","if arg4 <= 18446744073709551615 - 65536",
        "fn2_calc176 = arg4 + 65536","else",
        "fn2_calc176 = arg4 - (18446744073709551615 - 65536) - 1","end",
        "var fn2_calc177:u64 = 0","if fn2_calc175 == 1","fn2_calc177 = 4294967296",
        "else","fn2_calc177 = 0","end","var fn2_calc178:u64 = fn2_calc176",
        "if (fn2_calc178 / 4294967296) % 2 == 0",
        "fn2_calc178 = fn2_calc178 + fn2_calc177","end"],"first pass carry")
    prefix,n,flag,hit = z.Ints("prefix n flag hit")
    flags = prefix*65536+flag*2**32
    prove("15 first pass low bits",z.And(0<=prefix,prefix<16,0<=flag,flag<=1,0<=hit,hit<=1),
          z.And(words(flags+65536+hit*2**32),(flags+65536+hit*2**32)%65536==0))
    state = flags+n
    step = block([s.replace("step_fn2_calc","calc") for s in lines[3517:3523]],{"st_flags":state})
    prove("15 single filled market",z.And(0<=prefix,prefix<=16,0<=n,n<16,0<=flag,flag<=1),
          z.And(step.ok,step[757]==state+1,step[757]%65536==n+1))
    values = z.IntVector("takeover_requested",16)
    count = z.Sum([z.If(x>0,1,0) for x in values])
    check = z.And(words(*values),count==1)
    prove("15 nonzero request uniqueness",check,z.And(*(
          z.Implies(values[i]>0,values[j]==0) for i in range(16) for j in range(i+1,16))))


def frame(project,tag,source,row):
    actual = footprint(tag,source)
    direct = actual["direct_data_writes"]
    slots = ROLES[tag]
    if tag in (10,12,15):
        require(not actual["primitives"] and set(direct)==set(slots),"data only")
        header = {(a,b) for _,a,b in row["portfolio_write_ranges"] if a<104}
        require(header==({(i,i+1) for i in range(4,8)} if tag==12 else set()),"OnlySums")
        require(all(a>=48 or (tag==12 and (a,b)==(4,5))
                    for _,a,b in row["market_write_ranges"]),"MarketOf")
        if tag==15:
            single_hit(source)
        if tag==12:
            lines = [s.strip() for s in source.splitlines()]
            at = lines.index("portfolio.bankrupt = 1")
            require(lines[at-1:at+2]==["if spare != 0","portfolio.bankrupt = 1","end"],
                    "bankruptcy flag")
            # current_walk proves per-row increments exactly on Goes.
            gone = [z.Bool("goes_"+str(i)) for i in range(8)]
            spare = z.Sum([z.If(x,1,0) for x in gone])
            prove("12 HeaderStays",z.BoolVal(True),(spare!=0)==z.Or(*gone))
    else:
        primitive = ("initialize token account" if tag==0 else
                     "SPL signed by payer" if tag in (6,8,24) else "SPL signed by vault PDA")
        require(direct==[slots[0]] and actual["primitives"]==[primitive],"payment frame")
    # Fold any sequence of writes, one arbitrary observed word at a time.
    # Other program-owned fields and metadata are equally arbitrary.
    keys = dict(zip(sorted(set(slots)),z.IntVector("address",len(set(slots))),strict=True))
    first,second,third = [keys[k] for k in slots]
    watch,old,value,index = z.Ints("watched old value index")
    targets = [keys[k] for k in direct]+([] if tag in (10,12,15) else [second,third])
    target = z.Sum([z.If(index==i,k,0) for i,k in enumerate(targets)])
    domain = z.And(words(old,value),index>=0,index<len(targets),watch>=0,watch<2**256,
                   *(z.And(0<=k,k<2**256,k!=watch) for k in keys.values()))
    result = z.If(watch==target,value,old)
    prove("OnlyChanges "+str(tag),domain,result==old)
    return observations(project,"only_changes",1,{"balances.key":watch,"balances.observed":old,
            "target":target,"first":first,"second_key":second,"third":third,"value":value},
            {"balances.observed":result},None,domain,"OnlyChanges "+str(tag))


def verify(project,history):
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    refs,specs = {},[]
    for tag in ROLES:
        k = str(tag)
        row = history["selectors"][k]
        body = (project/inventory[k]["output"]).read_bytes()
        digest = sha256(body).hexdigest()
        require(inventory[k]["generated"] and digest==row["source_sha256"]
                ==inventory[k]["source_sha256"],"frame source "+k)
        refs[k] = digest
        source = body.decode("ascii")
        if tag==0:
            specs.append(initialize(project,source))
        specs.append(frame(project,tag,source,row))
    return dict(scope=__doc__,contracts=specs,source_sha256=refs,formal_equivalence=False,
                targets=["InitDex.VaultIsLocked","InitDex.StartsBacked","InitDex.NothingElseChanges",
                         "PayIn.NothingElseChanges","PotPayout.NothingElseChanges",
                         "Withdraw.NothingElseChanges","PortfolioText.OnlyTheseAccounts",
                         "PortfolioText.HeaderStays","TakeoverText.OnlyTheseAccounts"])
