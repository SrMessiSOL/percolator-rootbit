"""The zero-margin clause of Accounts.SumsExact, complementary to current_headers.

Each successful decoded row update preserves the following property: unused
and flat rows have zero locked, maintenance and initial margin. The transfer
between updates assumes the typed loader, the eight disjoint rows, the
checked scan and store semantics, and no external mutation (including the
matcher). On entry use Sane's side/raw relation and zero margins, including
on unvisited rows. Observe creation, both walks, clear, claim, both fill
roles and their finish passes. This local induction does not establish the
other clauses of Sane, arbitrary history, loading or compilation.
"""
import ast
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, WIDE, prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from current_count_trade import finish
from current_offer_witness import COMPARE, parse
from current_records import Opening
from current_trading import block
from current_walk import writes
from current_walk_call import PINS as WALKS
from rootbit_observations import observations
from source_claim import Claim, linear, promises
from source_offer import PINS, shape
from source_search import Indexed, contract
import source_walk as walk

Z = z.IntVal(0)
ONE = z.IntVal(1)
COLUMNS = (72,80,88)


def fixed(project,label,domain,active,side,columns):
    # Compare the actual stores to the same fields after normalizing.
    # Equality with that result is exactly the last clause of SumsExact.
    zero = z.And(*(v==0 for v in columns))
    prove(label,domain,z.And(active>=0,active<256,side>=0,side<256,words(*columns),
                             z.Implies(z.Or(active==0,side==0),zero)))
    fields = dict(zip(("balances.mm","balances.im","balances.locked"),columns,strict=True))
    return observations(project,"flat_columns",3,
        {"balances.key":Z,"occupied":active,"side":side,**fields},fields,None,domain,label)


class Slice:
    """Overapproximate a successful straight-line scalar fragment.

    Keep assignments, comparisons, branches and the word bounds. Omit
    rejection predicates. Products of two variables and quotients can
    take arbitrary unsigned values except for multiplication by 0 or 1.
    A missing prefix word is a fresh input shared by all its reads.
    Only constraints feeding the observed stores are needed.
    """

    def __init__(self,lines):
        self.env,self.rules,self.widths = {},{},{}
        code = "\n".join(["require tag == 0 else 30",*lines,"accept"])
        self.run(parse(code)[1:-1],z.BoolVal(True))

    def fresh(self,value=None,limit=WIDE):
        cell = z.FreshInt("field")
        self.rules[cell.get_id()] = (cell,limit,value)
        return cell

    def get(self,name):
        if name not in self.env:
            self.env[name] = self.fresh()
        return self.env[name]

    def expr(self,node):
        if isinstance(node,ast.Constant):
            return z.IntVal(node.value)
        if isinstance(node,ast.Name):
            return self.get(node.id)
        if isinstance(node,ast.Compare):
            require(len(node.ops)==1,"scalar comparison")
            return COMPARE[type(node.ops[0])](self.expr(node.left),self.expr(node.comparators[0]))
        if isinstance(node,ast.BinOp):
            a,b = self.expr(node.left),self.expr(node.right)
            if isinstance(node.op,ast.Add):
                return a+b
            if isinstance(node.op,ast.Sub):
                return a-b
            if isinstance(node.op,ast.Mult):
                if z.is_int_value(a) or z.is_int_value(b):
                    return a*b
                return z.If(z.Or(a==0,b==0),0,z.If(a==1,b,z.If(b==1,a,self.fresh())))
            require(isinstance(node.op,(ast.Div,ast.Mod)),"scalar operation")
            return z.If(a==0,0,self.fresh())
        if isinstance(node,ast.Call) and node.func.id in ("u64","u128"):
            return self.expr(node.args[0])
        require(isinstance(node,(ast.Call,ast.Attribute)),"unmodeled scalar "+ast.dump(node))
        return self.fresh()

    def run(self,body,path):
        for ins in body:
            if ins[0]=="if":
                test = self.expr(ins[1])
                self.run(ins[2],z.And(path,test))
                self.run(ins[3],z.And(path,z.Not(test)))
            elif ins[0]=="assign":
                _,target,right,wide = ins
                # Market writes are not read back by the row stores.
                if isinstance(target,ast.Attribute):
                    continue
                name = target.id
                rhs = self.expr(right)
                value = rhs if z.is_true(path) else z.If(path,rhs,self.get(name))
                # Reassignments to mutable locals retain the width of
                # their declaration, even when the branch doesn't run.
                limit = self.widths.setdefault(name,WIDE if wide else MAX)
                self.env[name] = self.fresh(z.simplify(value),limit)
            else:
                require(ins[0]=="require","unexpected scalar effect "+str(ins[0]))

    def domain(self,*outputs):
        pending,seen,facts = list(outputs),set(),[]
        while pending:
            term = pending.pop()
            n = term.get_id()
            if n in seen:
                continue
            seen.add(n)
            if n in self.rules:
                word,limit,value = self.rules[n]
                facts.extend([word>=0,word<=limit])
                if value is not None:
                    facts.append(word==value)
                    pending.append(value)
            else:
                pending.extend(term.children())
        return z.And(*facts)


def portfolio(project,source,tag):
    walk.parse(source,tag,count_closes=tag==12)
    lines = [""]+[s.strip() for s in source.splitlines()]
    require("let calc1:u64 = load8(portfolio, base + 1)" in lines and
            "let calc2:u64 = load64(portfolio, base + 48)" in lines and
            "if load8(portfolio, 136 + i * 96) != 0" in lines,
            "occupied walk record")
    if tag==12:
        stop,target = writes(lines)
        dest = [target[k] for k in ("mm","im","lock")]
        wipe = target["clear"]
    else:
        stop = lines.index("market.pool = calc172")
        dest,wipe = [109,126,182],189
        pos = lines.index("if calc189 == 1",stop)
        require(lines[pos:pos+5]==["if calc189 == 1","for calc190 in 0..12",
            "store64(tail(portfolio), offset + calc190 * 8, 0)","done","else"] and
            lines[pos+7:pos+10]==[f"store64(tail(portfolio), offset + {k}, calc{n})"
                for k,n in zip(COLUMNS,dest,strict=True)],"refresh margin stores")
    # Keep both zero-basis tests, the clipping, top-up, fallback and
    # liquidation joins. Allow arbitrary incoming price calculations.
    s = Slice(lines[lines.index("var calc106:u64 = 0"):stop])
    clear = s.env["calc"+str(wipe)]==1
    values = [z.If(clear,0,s.env["calc"+str(n)]) for n in dest]
    side,units = s.get("calc1"),s.get("calc2")
    domain = z.And(s.domain(*values,side,units),side<=2,units<=MAX,(side==0)==(units==0))
    return fixed(project,"SumsExact walk "+str(tag),domain,z.If(clear,0,1),
                 z.If(clear,0,side),values)


def trades(project,tag,source):
    shape(tag,source)
    lines = [x.strip().replace("step_fn2_calc","calc") for x in source.splitlines()]
    roles = ("taker","loser") if tag==15 else ("bid","ask")
    # Start just before the raw unit updates used by current_count_trade.
    # Both possible assignments of buyer and seller are left in the body.
    shift = {11:0,15:139,23:29}[tag]
    start = lines.index(f"var calc{398+shift}:u64 = 0")
    stop = lines.index(f"store64(tail({roles[0]}), step_tail_0 + 0, step_fn4_calc5)")
    try:
        stage = Slice(lines[start:stop])
    except Exception as error:
        error.add_note("while reading fill "+str(tag)+" lines "+str((start,stop)))
        raise
    reports = []
    for i,role in enumerate(roles):
        label = f"SumsExact {tag} {role}"
        stores = [x for x in lines if x.startswith(f"store64(tail({role}), ")]
        require(len(stores)==(13 if tag==15 else 14),"trade write frame")
        def value(at):
            prefix = f"store64(tail({role}), step_tail_{i} + {at}, "
            statement, = [x for x in stores if x.startswith(prefix)]
            return stage.env[statement[len(prefix):-1]]
        packed = value(0)
        columns = [value(offset) for offset in COLUMNS]
        domain = stage.domain(packed,*columns)
        prove(label+" occupied and packed",domain,z.Or(packed==1,packed==257,packed==513))
        side = z.If(packed==1,0,z.If(packed==257,1,2))
        reports.append(fixed(project,label,domain,ONE,side,columns))
        # A subsequent finish visit can only clear all twelve words or
        # reassign the lock before that clear. The latter also preserves
        # the clause for a retained flat claim, including a zero top-up.
        finish(tag,lines,i,role)
        if tag!=15:
            n = 9+16*i
            state = "finishstate"+str(1+5*i)
            at = lines.index(f"let finishcalc{n}:u64 = load64({role}, 224 + finish{i}pos)")
            require(lines[at+1]==f"let finishcalc{n+1}:u64 = load64({role}, 208 + finish{i}pos)"
                    and stores[-2]==f"store64(tail({role}), finish{i}pos + 88, finishcalc{n+9})",
                    "finish margin and lock")
            free,units,gain = z.Ints("free units gain")
            calc = block([x.replace("finishcalc","calc") for x in lines[at+4:at+48]],
                         {state:free,n:Z,n+1:Z,n+2:units,n+3:gain})
            prove(label+" finish",words(free,units,gain),
                  z.And(calc.ok,*calc.flags,calc[n+9]==0))
    return reports


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,
            "SumsExact project")
    refs,contracts = {},[]
    frames = history["selectors"]
    writers = [t for t in TAGS if any(hi>136 for _,lo,hi in frames[str(t)]["portfolio_write_ranges"])]
    require(writers==[5,10,11,12,13,15,17,23],"SumsExact row writer set")
    def source(tag):
        key = str(tag)
        row = inventory[key]
        data = (project/row["output"]).read_bytes()
        digest = sha256(data).hexdigest()
        require(row["generated"] and digest==row["source_sha256"]==frames[key]["source_sha256"]
                ==build["bindings"][key]["source"],"SumsExact binding "+key)
        if tag in WALKS or tag in PINS:
            require(digest==(WALKS if tag in WALKS else PINS)[tag][1],"SumsExact pin "+key)
        refs[key] = digest
        return data.decode("ascii")

    opening = Opening(source(5))
    for i in range(8):
        base = 136+i*96
        cells = [opening.after["portfolio",base+offset,8] for offset in COLUMNS]
        header = opening.after["portfolio",base,8]
        created = z.And(*opening.domain,opening.ok)
        prove("SumsExact empty row "+str(i),created,header==0)
        contracts.append(fixed(project,"SumsExact new "+str(i),created,
                               header%256,header/256%256,cells))

    for tag in (10,12):
        contracts.append(portfolio(project,source(tag),tag))
    for tag in (11,15,23):
        contracts.extend(trades(project,tag,source(tag)))

    clear = Indexed(source(13))
    success = z.And(contract(clear)["domain"],clear.ok)
    header = clear.row[0]
    prove("SumsExact clear or retain claim",success,header/256%256==0)
    contracts.append(fixed(project,"SumsExact clear",success,header%256,header/256%256,
                           [clear.row[offset] for offset in COLUMNS]))

    claim = Claim(source(17))
    _,effects,prod,ratio = promises(claim)
    x,y = z.Ints("flat_product flat_share")
    def read(expr):
        return linear(z.simplify(z.substitute(expr,(ratio,y),(prod,x))))
    success = z.And(*claim.domain,read(claim.ok),x>=0,x<=MAX**2,y>=0,y<=MAX**2)
    cells = {at:read(v) for at,v in claim.clear}
    prove("SumsExact claim wipe",success,z.And(read(effects["Frame"]),cells[0]==0))
    contracts.append(fixed(project,"SumsExact resolved claim",success,
        cells[0]%256,cells[0]/256%256,[cells[offset] for offset in COLUMNS]))
    return dict(scope=__doc__,targets=["Headline.KeepsSane","Headline.StaysSane"],
                source_sha256=refs,writers=writers,contracts=contracts,
                history_proved=False,formal_equivalence=False)
