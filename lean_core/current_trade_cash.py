"""Never 5, internal redistribution on the generated 11 and 23 handlers.

Audit/Accounts counts free and locked cash, the realized pool,
cross-margin buffer, reward and bankruptcy buffer in owedBy. Unpaid gains and
outstanding advances are excluded. Assume successful checked execution,
the stated layouts, Sane initial sums, disjoint portfolios and ordered
unique market visits, stable unvisited records and correct tail indexing.
The matcher does not mutate Core records or decrease vault tokens.
Prove the local identity for arbitrary losses after netting and paid gains,
including both fee directions. Funding eligibility, CPI execution, the
rest of EntryStep, compilation and history are outside this check.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_equity import finish, handoff, place, topup
from current_trading import block, charges, chunk, common, observe
from source_offer import PINS, shape
from source_walk import layout


def collect(project,tag,lines,i):
    # Arbitrary net loss left after booking. One transfer from the lock
    # followed by one from free capital, each repaying advances first.
    held = ("step_read_31","step_read_38")[i] if tag==11 else (55,62)[i]
    d = 52*i
    pool,insurance,lent,lock,loss = z.Ints("pool insurance lent locked loss")
    source = ("step_read_6","step_read_7","step_read_9") if i==0 else (128,126,129)
    env = {**dict(zip(source,(pool,insurance,lent),strict=True)),held:lock,110+d:loss}
    body = chunk(lines,112+d,6)+chunk(lines,116+d,28)+chunk(lines,123+d,28)
    p = block(body,env)
    domain = z.And(words(*env.values()),p.ok)
    lock_out,debt = p[121+d],p[123+d]
    pool_out,insurance_out = p[128+d],p[126+d]
    repaid = p[116+d]+p[125+d]
    label = f"Never 5 trade {tag} loss {i}"
    prove(label,domain,z.And(
          repaid<=loss,lock_out+loss==lock+debt,
          pool_out+insurance_out==pool+insurance+loss))
    return observe(project,"trade_cash_loss",1,dict(loss=loss,repaid=repaid),
        dict(pool=pool,insurance=insurance,locked=lock),
        dict(pool=pool_out,insurance=insurance_out,locked=lock_out,debt=debt),domain,label)


def pay(project,tag,lines):
    # calc180 and calc178 are the final balances of the two collections.
    # Only amounts actually paid to the two locks enter the identity.
    start = lines.index(f"require calc122 <= {MAX} - calc174 else 34")
    keys = (122,174,121,173,166,194,4,180,178,181)
    env = dict(zip(keys,z.Ints("gain_a gain_b left right owed funds active pool insurance lent"),
                   strict=True))
    p = block(lines[start:start+2]+chunk(lines,195,80),env)
    domain = z.And(words(*env.values()),p.ok)
    label = f"Never 5 trade {tag} joint payment"
    prove(label,domain,z.And(p[209]+p[210]==p[198],
          p[205]+p[202]+p[211]+p[212]==env[180]+env[178]+env[121]+env[173]))
    for i in range(2):
        place(tag,lines,i)
    return observe(project,"trade_cash_gains",1,dict(left_paid=p[209],right_paid=p[210]),
        dict(pool=env[180],insurance=env[178],left_lock=env[121],right_lock=env[173]),
        dict(pool=p[205],insurance=p[202],left_lock=p[211],right_lock=p[212]),domain,label)


def reward(project,tag,lines):
    # The two transfers cancel regardless of the sign of the price gap.
    # Bind the exact charged words as well as the stored sum of fees.
    contract = charges(project,tag,lines)
    end = lines.index("var calc313:u64 = 0")
    sign,gap,left,right,old = z.Ints("direction difference left_fee right_fee old_reward")
    p = block(chunk(lines,295,12)+lines[end-8:end],
              {58:sign,294:gap,302:left,308:right,"step_read_11":old})
    prove(f"Never 5 trade {tag} fees and signed difference",
          z.And(words(sign,gap,left,right,old),p.ok),
          z.And(p[309]+p[310]+old==p[295]+p[296]+p[312],
                p[295]+p[296]==gap,p[312]==old+left+right))
    return contract


def compose(tag):
    # The market scan is at most 16 entries but there can be at most
    # eight paid fills. Empty terms are zero. Keep contributions as
    # integers, since their sums across accounts can exceed a word.
    def terms(names,n):
        return [z.IntVector(k,n) for k in names.split()]

    cash,final_cash,untouched,allocated,locked,final_locked = terms(
        "cash final_cash untouched allocated locked final_locked",2)
    pool,insurance,rewards,buffer,after_pool,after_insurance,after_rewards,after_buffer = terms(
        "pool insurance reward buffer after_pool after_insurance after_reward after_buffer",8)
    old,kept,debts,freed,gets,pays = terms("old kept debt freed gets pays",16)
    after_first,after_second = terms("after_first after_second",8)
    remaining,available = terms("remaining available",16)
    market = z.Sum(pool)+z.Sum(insurance)+z.Sum(rewards)+z.Sum(buffer)
    final_market = z.Sum(after_pool)+z.Sum(after_insurance)+z.Sum(after_rewards)+z.Sum(after_buffer)
    conditions = []
    for i in range(8):
        # The two physical rows may be in either order. The same market
        # receives both collections, pays both locks and keeps both fees.
        a,b = i,i+8
        conditions.extend([
            after_first[i]+remaining[a]==pool[i]+insurance[i]+old[a]+debts[a],
            after_second[i]+remaining[b]==after_first[i]+old[b]+debts[b],
            after_pool[i]+after_insurance[i]+available[a]+available[b]==
                after_second[i]+remaining[a]+remaining[b],
            available[a]==kept[a]+freed[a],available[b]==kept[b]+freed[b],
            pays[a]+pays[b]+rewards[i]==gets[a]+gets[b]+after_rewards[i],
            after_buffer[i]==buffer[i]])
    for j in range(2):
        # finish checks the actual cash expression, lock sum and top-up
        # induction. Here the initial lock sum includes unvisited rows.
        def total(values):
            return z.Sum([values[8*j+k] for k in range(8)])
        conditions.extend([
            locked[j]==untouched[j]+total(old),
            final_locked[j]==untouched[j]+total(kept)+allocated[j],
            final_cash[j]+total(debts)+total(pays)+allocated[j]==cash[j]+total(freed)+total(gets)])
    old_records = market+z.Sum(cash)+z.Sum(locked)
    new_records = final_market+z.Sum(final_cash)+z.Sum(final_locked)
    vault,next_vault = z.Ints("vault next_vault")
    prove(f"Never 5 trade {tag} internal redistribution",
          z.And(*conditions,vault<=next_vault),
          z.And(old_records==new_records,new_records+vault<=old_records+next_vault))


def destinations(tag,lines,shared,frame):
    header, = [s for s in lines if s.startswith("account trade_books ")]
    size,fields = layout(header,"account trade_books remaining group 16 market owned ")
    ranges = {tuple(r) for r in frame["market_write_ranges"]}
    for name,offset,read,write in (("realizedPool",360,6,205),("insurance",368,7,202),
                                    ("rewardAccrued",400,11,312)):
        require(size==472 and fields[name]==(offset,8) and
                ("market",offset,offset+8) in ranges and
                lines.count(f"let step_read_{read}:u64 = market.{name}")==1 and
                [s for s in shared if s.startswith(f"market.{name} = ")]==
                [f"market.{name} = calc{write}"],"recorded market balance "+name)
    require(fields["buffer"]==(392,8) and all(b<=392 or a>=400 for _,a,b in ranges),
            "bankruptcy buffer changed")
    require(frame["external_calls"]==(1 if tag==23 else 0),"unexpected trade invocation")
    if tag==23:
        invoke, = [s for s in lines if s.startswith("invoke(")]
        require(invoke.startswith("invoke(owner_program(matcher_program, context, ask.matcher), "
                "[write(context), read(ask), read(instructions)], "), "matcher account frame")
    require("require step_tail_0 <= 672 else 35" in lines and
            "require step_tail_1 <= 672 else 35" in lines,"position bounds")
    handoff(tag,lines)


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==history["reference"]==UPSTREAM and
            build["compiler"]==history["compiler"]==CURRENT_COMPILER,"trade cash build")
    contracts,selectors = [],{}
    for tag in (11,23):
        key = str(tag)
        row = inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        frame = history["selectors"][key]
        require(row["generated"] and digest==PINS[tag][1]==row["source_sha256"]==
                build["bindings"][key]["source"]==frame["source_sha256"],"trade cash "+key)
        source = raw.decode("ascii")
        shape(tag,source)
        lines = [s.strip().replace("step_fn2_calc","calc") for s in source.splitlines()]
        shared = common(tag,lines)
        destinations(tag,lines,shared,frame)
        contracts.extend(collect(project,tag,shared,i) for i in range(2))
        contracts.extend([pay(project,tag,shared),reward(project,tag,shared)])
        suffix = lines[lines.index("require input_capT >= st_dT else 107"):]
        final = [s.replace("finishcalc","calc") for s in suffix]
        for i,(role,side) in enumerate((("bid","T"),("ask","M"))):
            contracts.append(topup(project,tag,final,i,role))
            contracts.append(finish(project,tag,final,i,role,side))
        compose(tag)
        selectors[key] = dict(source_sha256=digest)
    return dict(target="Never.RecordsFollowTheVault",scope=__doc__,selectors=selectors,
                contracts=contracts,formal_equivalence=False,history_proved=False)
