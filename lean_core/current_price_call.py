"""One decoded selector 4 invocation against Cranks.Price.Works.

Interpret the entire generated handler once, including both index updates,
their shared funding computation, stores and event. At a boundary, name each
live output with an equality to the emitted expression. Only multiplication
of two variable words and division by a variable have arithmetic cuts. Their
operands are retained. Check the admission implication in both directions
on a linear relaxation that includes the exact arithmetic under Limits.

Prove the base and successor equations for the Funding.owedAt progression.
The arithmetic cut instantiations, standard finite-list induction, typed loader
and working clock are the boundary. No compiler, runtime or Lean equivalence.
"""
import ast
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, least, prove, require, words
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_funding import TOP, LIMIT, division, move, rounded_charge
from rootbit_observations import observations
from source_market import fits
from source_price import Price, required, CENTER, UNIT, WINDOW, PRICE_LIMIT


# Zero-based source locations. An unexpected expression or extra nonlinear
# instruction is rejected. A repeated numerator uses the very same symbol.
CUTS = {
    (123,ast.Mult):("budget_num","u128(market.mark) * u128(reg21)"),
    (155,ast.Mult):("notional_num","u128(reg33) * u128(value)"),
    (195,ast.Div):("speed","reg41 / reg42"),
    (305,ast.Div):("whole","reg67 / reg44"),
    (317,ast.Mult):("elapsed","u128(reg44) * u128(reg47)"),
    (339,ast.Div):("horizon","reg78 / reg44"),
    (355,ast.Mult):("rectangle","u128(reg69) * u128(reg76)"),
    (356,ast.Mult):("scaled","u128(reg44) * u128(reg76)"),
    (358,ast.Mult):("discount","u128(reg83) * u128(reg84)"),
    (468,ast.Mult):("funding_num","u128(reg106) * u128(market.mark)"),
    (496,ast.Div):("charged",
        "(u128(reg113) * u128(7200000000000) + u128(reg115 - 1)) / u128(reg115)"),
}
for _side,_offset,_at in (("long",0,627),("short",37,768)):
    _n = f"u128(reg{144+_offset}) * u128(reg132)"
    _u = f"u128(reg{139+_offset})"
    CUTS[_at,ast.Mult] = CUTS[_at+3,ast.Mult] = (_side+"_num",_n)
    CUTS[_at,ast.Div] = (_side+"_q",_n+" / "+_u)
    CUTS[_at+4,ast.Mult] = (_side+"_whole",f"u128(reg{146+_offset}) * "+_u)


# First expression of each next region and the results crossing its boundary.
EDGES = {
    37: ("prefix",()),
    165: ("budget",(5,6,15,16,31,34)),
    199: ("config",(41,44)),
    291: ("slots",(47,59,67)),
    355: ("fade",(69,76)),
    361: ("sum",(87,)),
    527: ("funding",(89,106,109,113,115,123)),
    584: ("step",(127,132)),
    719: ("long",(139,144,146,149,167,173)),
    860: ("short",(176,181,183,186,204,210)),
}


class Invocation(Price):
    """Capture guards and connect adjacent regions by SSA equalities."""
    def __init__(self, source):
        lines = [s.strip() for s in source.splitlines() if s.strip()]
        require(len(lines)==869 and lines[860]=="market.long_k = reg173" and
                lines[867]=="log64(4, now, value, 0, 0)","unreviewed Price source")
        # CheckedSource consumes a synthetic five-word log while loading
        # the declarations. Price consumes each subsequent expression once.
        self.positions = iter([-1]*5+[i for i in range(5,867)
                                if lines[i] not in ("else","end")]+[867]*5)
        self.offset = 0
        self.gates,self.links,self.guards = {},{},{}
        self.seen,self.operands,self.values = set(),{},{}
        super().__init__(source)
        self.finish("stores",())
        require(next(self.positions,None) is None and self.seen==set(CUTS),
                "unmatched Price expressions")
        require(self.gates["prefix"].eq(self.prefix),"Price prefix split")

    def finish(self,name,results):
        require(z.is_true(self.path),"open Price branch at "+name)
        self.guards[name] = tuple(self.constraints[self.offset:])
        self.gates[name] = z.simplify(z.And(*self.guards[name]))
        self.offset = len(self.constraints)
        links = []
        for n in results:
            key = "reg"+str(n)
            out = z.Int("out_"+key)
            links.append(out==self.env[key])
            self.env[key] = out
        self.links[name] = z.And(*links)

    def expr(self,text):
        self.at = next(self.positions)
        if self.at in EDGES:
            self.finish(*EDGES[self.at])
        return super().expr(text)

    def typed(self,node):
        if not isinstance(node,ast.BinOp):
            return super().typed(node)
        key = self.at,type(node.op)
        if key not in CUTS:
            return super().typed(node)
        name,pattern = CUTS[key]
        require(key not in self.seen and ast.dump(node)==ast.dump(ast.parse(pattern,mode="eval").body),
                "changed wide operands "+name)
        self.seen.add(key)
        a,x = self.typed(node.left)
        b,y = self.typed(node.right)
        width = max(8,x,y)
        require(0<x<=16 and 0<y<=16,"non-scalar cut")
        if isinstance(node.op,ast.Div):
            self.guard(b>0)
        if name in self.operands:
            old_a,old_b,_ = self.operands[name]
            require(a.eq(old_a) and b.eq(old_b),"inconsistent repeated product")
        self.operands[name] = a,b,self.path
        v = self.values.setdefault(name,z.Int("cut_"+name))
        self.guard(fits(v,width))
        return v,width

    def reg(self,n):
        return self.env["reg"+str(n)]



class Chain:
    """Induct over the guards in this one invocation.

    Each live result is defined by its source equality. The facts forwarded
    to the next region are proved, never supplied by its caller. Each cut law
    applies at entry to that region. Missing values on already refused paths
    may be filled by arbitrary in-range observations.
    """
    def __init__(self,p,domain):
        self.p = p
        self.known = [domain]
        self.expected,self.results = {},{}

    def check(self,name,law,allowed,*facts,keep=(),carry=None,bounds=None):
        p = self.p
        base = z.And(*self.known,law,p.links[name])
        label = "Price.Works "+name
        prove(label+" admission iff",base,p.gates[name]==allowed)
        if name in ("long","short"):
            # Show the quotient and recovered low-word remainder first.
            # Branch on the very same direction bit as the movement
            # expression. Preserve the full result on both branches.
            prefix = z.And(base,allowed)
            cuts = z.And(*facts[:2])
            prove(label+" division outputs",prefix,cuts)
            wins = p.reg(127)==int(name=="long")
            # Remove the nested low-word products from the two final
            # writes by congruence.  The two middle SSA links bind the
            # quotient and the low-word difference we just proved.
            # Check both equalities and the substitution on the actual
            # link expressions before using the smaller set of premises.
            require(z.is_bool(carry) and z.is_bool(bounds),"missing index inputs")
            links = p.links[name].children()
            require(len(links)==6,"index SSA arity")
            changes = []
            for link,cut in zip(links[2:4],facts[:2]):
                require(z.is_eq(link) and z.is_eq(cut) and link.arg(0).eq(cut.arg(0)),
                        "unexpected index SSA result")
                changes.append((link.arg(1),cut.arg(1)))
            writes = z.And(*links[-2:])
            small = z.substitute(writes,*changes)
            prove(label+" division substitution",z.And(p.links[name],cuts),small)
            prove(label+" movement bounds",prefix,bounds)
            # A stronger local lemma: discard all unrelated funding,
            # previous-side and wide-product constraints, after checking
            # that the full invocation implies every remaining premise.
            local = z.And(cuts,bounds,allowed,small)
            prove(label+" movement inputs",z.And(prefix,cuts,small,bounds),local)
            result = z.And(*facts,*keep)
            for side in (True,False):
                for crossing in (True,False):
                    direction = z.And(wins==side,carry==crossing)
                    suffix = str((side,crossing))
                    reach = z.SolverFor("QF_LIA")
                    reach.set(timeout=60_000)
                    reach.add(prefix,cuts,direction)
                    require(reach.check()==z.sat,label+" unreachable or unknown branch "+suffix)
                    prove(label+" results "+suffix,z.And(local,direction),result,
                          timeout_ms=60_000)
        elif facts or keep:
            prove(label+" results",z.And(base,allowed),z.And(*facts,*keep))
        self.results[name] = z.And(*facts,*keep)
        self.known.extend(keep)
        self.expected[name] = allowed

    def compose(self):
        p = self.p
        require(list(self.expected)==list(p.gates) and p.offset==len(p.constraints),
                "incomplete Price guard coverage")
        # Every region above proves equality when all earlier regions
        # accept. Instantiate the propositional short-circuit rule with
        # *exactly* those regions, including the final stores.
        n = len(self.expected)
        a = [z.Bool("source_"+str(i)) for i in range(n)]
        b = [z.Bool("allowed_"+str(i)) for i in range(n)]
        rule = z.And(*(z.Implies(z.And(*a[:i]),a[i]==b[i]) for i in range(n)))
        prove("Price.Works first refusal or complete success",rule,z.And(*a)==z.And(*b))
        inst = [*zip(a,p.gates.values()),*zip(b,self.expected.values())]
        guards = [g for name in self.expected for g in p.guards[name]]
        require(z.simplify(z.And(*guards)).eq(p.ok),"Price source guard partition")
        combined = z.substitute(z.And(*b),*inst)
        # Repeat with the concrete stage conditions. The premise is the
        # collection of implications discharged above, never handler success.
        prove("Price.Works composed source iff",z.substitute(rule,*inst),
              z.substitute(z.And(*a),*inst)==combined)
        return combined


def absolute(x):
    return z.If(x>=0,x,-x)


def owed_induction():
    """List.range' from span has no terms at 0 and appends from+i at i+1.

    Prove the doubled sum by ordinary induction on the length *before*
    truncating the fading premium. This distinction accounts for the
    zero tail within the counted range. Reals below are a relaxation;
    adjacent indices and ceiling boundaries use integer discreteness.
    """
    j,k = z.Ints("offset cutoff")
    prove("Funding.owedAt integer alternatives",z.And(j>=0,k>=0),
          z.Or(j+1<=k,j>=k))
    num,den,q = z.Reals("initial den q")
    # q = floor((initial+den-1)/den). Only integrality is needed
    # to replace the strict upper quotient bound by a unit gap.
    a,b = z.Ints("dividend upper_multiple")
    prove("Funding.owedAt integral floor bound",a<b,a+1<=b)
    prove("Funding.owedAt ceiling boundary",z.And(
          num>=0,den>=1,q>=0,q*den<=num+den-1,num+den<=(q+1)*den),
          z.And((q-1)*den<num,num<=q*den),"QF_NRA")

    size,speed,skip,i,h = z.Reals("premium_abs speed from_slot length positive_slots")
    def pos(v):
        return z.If(v>0,v,0)
    first = pos(size-speed*skip)
    term = pos(size-speed*(skip+i))
    base = z.And(size>=0,speed>=0,skip>=0,i>=0,h>=0)
    prove("Funding.owedAt translate start",base,term==pos(first-speed*i),"QF_NRA")

    # The remaining induction is valid for every nonnegative first
    # term, in particular for the translated one proved above.
    first = num
    term = pos(first-speed*i)
    base = z.And(first>=0,speed>=0,i>=0,h>=0)
    def twice(d,s,n):
        return n*(2*d-s*(n-1))

    def total(length):
        n = z.If(speed==0,length,least(length,h))
        return twice(first,speed,n)

    prove("Funding.owedAt empty list",base,total(0)==0,"QF_NRA")
    boundary = z.And(speed>0,(h-1)*speed<first,first<=h*speed)
    for label,case in (("constant",speed==0),
                       ("positive",z.And(boundary,i+1<=h)),
                       ("exhausted",z.And(boundary,i>=h))):
        prove("Funding.owedAt append "+label,z.And(base,case),
              total(i+1)==total(i)+2*term,"QF_NRA")

    # With exact product cuts, the handler subtracts the triangle
    # from the rectangle. At count 0 the wrapped predecessor is MAX.
    d,s,n = z.Reals("first speed count")
    disc = (s*n)*z.If(n==0,MAX,n-1)
    prove("Funding.owedAt emitted progression",z.And(d>=0,s>=0,n>=0),
          2*d*n-disc==twice(d,s,n),"QF_NRA")


def verify(project,history):
    build = json.loads((project/"build.json").read_bytes())
    row = json.loads((project/"inventory.json").read_bytes())["selectors"]["4"]
    raw = (project/"signed_update.root").read_bytes()
    digest = sha256(raw).hexdigest()
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER and
            row["generated"] and not row["linked_only"] and row["output"]=="signed_update.root" and
            row["source_sha256"]==build["bindings"]["4"]["source"]==digest and
            history["selectors"]["4"]["source_sha256"]==digest,"price source binding")
    p = Invocation(raw.decode("ascii"))
    m,r,v = p.before_word,p.reg,p.values
    change,cfg,mark,last,premium,since,old = (m(i) for i in (240,272,280,288,296,440,448))
    value = p.ix[1,8]
    limits = z.And(*p.domain,change<=1500,mark<=PRICE_LIMIT,
                   m(320)<=m(336),m(328)<=m(344),m(336)<=10**16,m(344)<=10**16,
                   absolute(premium-CENTER)<=TOP,absolute(old-CENTER)<=2*LIMIT)
    chain = Chain(p,limits)
    yes = z.BoolVal(True)
    chain.check("prefix",yes,required(p),keep=(required(p),))

    empty = z.And(*(m(i)==0 for i in (320,328,336,344)))
    delta = absolute(value-mark)
    bps = z.If(z.And(p.clock-last==1,change>1),change/2,change)
    oi = z.If(m(320)>m(328),m(320),m(328))
    bn,nn = v["budget_num"],v["notional_num"]
    cap,exposure = bn/10000,(nn+999999)/1000000
    budget = z.And(z.Or(empty,delta<=cap),exposure<=10**17)
    # Bind operands even if a later gate rejects this update.
    prove("Price.Works budget operands",z.And(*chain.known,p.links["budget"]),z.And(
        r(6)==delta,(r(15)==1)==empty,p.operands["notional_num"][0]==oi,
        z.Implies(z.Not(empty),p.operands["budget_num"][1]==bps)))
    chain.check("budget",z.And(0<=bn,bn<=PRICE_LIMIT*1500,0<=nn,nn<=MAX*PRICE_LIMIT),
                budget,r(5)==z.If(value>=mark,1,0),r(34)==exposure,
                r(16)==z.If(empty,0,(cap-delta)*10000),r(31)==delta*10000,
                keep=(words(r(5),r(31),r(16)),r(5)<=1,r(16)+r(31)<=10**16))

    top,fade = least(change,(cfg/2**32)%65536)*100000000,cfg/2**48
    speed = v["speed"]
    chain.check("config",z.And(words(speed),speed<=top),yes,
                r(41)==top,r(44)==z.If(fade==0,0,speed),p.reg(42)==fade,
                keep=(words(r(41),r(44)),r(41)<=TOP,r(44)<=r(41)))
    owed_induction()
    end = last+least(p.clock-last,WINDOW)
    start = z.If(last>=since,last,since)
    from_slot = start-since
    to_slot = z.If(end>=since,end-since,0)
    span = z.If(to_slot>=from_slot,to_slot-from_slot,0)
    chain.check("slots",yes,yes,r(47)==from_slot,r(59)==span,
                r(67)==absolute(premium-CENTER),
                keep=(words(r(47),r(59),r(67)),r(67)<=TOP,r(59)<=WINDOW,
                      z.Implies(premium==CENTER,r(67)==0)))
    whole,elapsed,horizon = v["whole"],v["elapsed"],v["horizon"]
    initial = z.If(elapsed>r(67),0,r(67)-elapsed)
    decay = z.And(words(whole,horizon),0<=elapsed,elapsed<=MAX**2,
                  z.If(r(44)==0,elapsed==0,(whole<r(47))==(elapsed>r(67))))
    chain.check("fade",decay,yes,r(69)==initial,
                z.Implies(r(44)>0,p.operands["horizon"][0]==initial+r(44)-1),
                r(76)==z.If(r(44)==0,r(59),least(r(59),horizon)),
                keep=(words(r(69),r(76)),r(69)<=TOP,r(76)<=WINDOW,
                      z.Implies(premium==CENTER,r(69)==0)))

    rect,scaled,disc = v["rectangle"],v["scaled"],v["discount"]
    triangle = z.And(words(rect,scaled,disc),rect<=LIMIT,scaled<=LIMIT,
                     disc<=rect,disc%2==0,z.Implies(r(76)==0,z.And(scaled==0,rect==0)),
                     z.Implies(r(69)==0,rect==0))
    chain.check("sum",triangle,yes,2*r(87)==2*rect-disc,
                p.operands["discount"][0]==scaled,
                p.operands["discount"][1]==z.If(r(76)==0,MAX,r(76)-1),
                keep=(words(r(87)),r(87)<=LIMIT,z.Implies(premium==CENTER,r(87)==0)))

    rounded_charge()
    accrued = old+z.If(premium>=CENTER,r(87),-r(87))
    signed_sum = z.If(premium>CENTER,r(87),z.If(premium<CENTER,-r(87),0))
    prove("Funding.owedAt signed premium",z.And(*chain.known),
          accrued-CENTER==old-CENTER+signed_sum)
    mag = z.If(empty,0,absolute(accrued-CENTER))
    num,charged = v["funding_num"],v["charged"]
    due = num/UNIT
    fee = least(due,r(16))
    left = least(mag-charged,r(41)*WINDOW)
    owed = CENTER+z.If(accrued<CENTER,-left,left)
    charge = z.And(0<=num,num<=3*LIMIT*PRICE_LIMIT,words(charged),charged<=mag,
                   z.Implies(z.Or(mag==0,mark==0),num==0))
    chain.check("funding",charge,yes,r(89)==accrued,r(106)==mag,r(109)==z.If(accrued<CENTER,1,0),
                r(113)==fee,r(115)==z.If(mark==0,1,mark),r(123)==owed,
                z.Implies(accrued==CENTER,r(113)==0),
                keep=(words(r(109),r(113),r(123)),r(109)<=1,r(113)+r(31)<=10**16))
    gain = z.If(r(5)==1,r(31),-r(31))+z.If(r(109)==1,r(113),-r(113))
    chain.check("step",yes,yes,r(132)==absolute(gain),
                z.If(r(127)==1,r(132),-r(132))==gain,
                keep=(words(r(127),r(132)),r(127)<=1,r(132)<=10**16))

    # Convert the emitted sign into the exact one in Price.gain. At a
    # zero tie Lean chooses the long side. The handler is allowed to
    # choose either since both quotients and fractions are then zero.
    signed_fee = z.If(accrued>CENTER,fee,z.If(accrued<CENTER,-fee,0))
    exact_gain = (value-mark)*10000-signed_fee
    prove("Price.Works decoded gain",z.And(*chain.known,chain.results["budget"],
          chain.results["funding"],chain.results["step"]),z.And(
              r(132)==absolute(exact_gain),
              z.Implies(exact_gain!=0,(r(127)==1)==(exact_gain>0))))

    # Compare over every admissible projection, including those where
    # the prefix, budget, notional, first index or second index refuses.
    # A rejected prefix does not run subsequent divisions; extend any
    # such trace with e.g. zero quotient and zero remainder.
    interface = [limits,words(cap,r(127)),exposure>=0,r(127)<=1]
    before = {"tag":p.ix[0,1],"signature":z.If(p.signed,1,0),"marker":m(0,4),
              "funds":p.meta["market"]["lamports"],"status":m(4,1),"updater":m(48,32),
              "authority.key":p.meta["authority"]["key"],"balances.key":p.meta["market"]["key"],
              "balances.mark":mark,"balances.last":last,"price":value,"slot":p.clock,
              "distance":delta,"budget":cap,"notional":least(exposure,MAX),"wins":r(127)}
    after = {"balances.mark":value,"balances.last":p.clock}
    stores = [p.after_word(280)==value,p.after_word(288)==p.clock,p.after_word(448)==r(123)]
    division()
    for name,off,addr in (("long",0,0),("short",37,8)):
        raw,oi = m(336+addr),m(320+addr)
        k,res = m(304+addr),m(424+addr)
        units = z.If(raw==0,1,raw)
        contracts = z.If(raw==0,1,oi)
        win = r(127)==int(name=="long")
        q,num,whole = (v[name+"_"+suffix] for suffix in ("q","num","whole"))
        fraction = num-whole
        division_law = z.And(0<=num,num<=MAX**2,0<=whole,whole<=MAX**2,
                             words(q,fraction),fraction<units,q<=r(132),
                             z.Implies(q==r(132),fraction==0))
        index,credit = move(k,res,units,q,fraction,win)
        tie_k,tie_r = move(k,res,units,q,fraction,z.BoolVal(name=="long"))
        prove("Price.Works "+name+" zero gain tie",z.And(limits,division_law,
              r(132)==0),z.And(q==0,fraction==0,index==tie_k,credit==tie_r))
        prove("Price.Works "+name+" shared numerator operands",z.And(
            *chain.known,p.links[name]),z.And(
                r(139+off)==units,r(144+off)==contracts,
                p.operands[name+"_num"][1]==r(132),
                p.operands[name+"_whole"][0]==q,
                (r(127 if name=="long" else 174)==1)==win))
        previous = least(res,units-1)
        chain.check(name,division_law,words(index),r(146+off)==q,r(149+off)==fraction,
                    credit>=0,credit<units,carry=z.If(win,fraction>=units-previous,fraction>previous),
                    bounds=z.And(words(raw,k,res,r(127),q,fraction),r(127)<=1,
                                 raw<=10**16,fraction<units),
                    keep=(r(173+off)==index,r(167+off)==credit,words(r(173+off),r(167+off))))
        stores.extend([p.after_word(304+addr)==index,p.after_word(424+addr)==credit])
        interface.extend([words(q,fraction),fraction<units])
        before.update({name+"_raw":raw,name+"_parts":units,name+"_quot":q,name+"_frac":fraction,
                       "balances."+name+"_k":k,"balances.rem_"+name:res})
        after.update({"balances."+name+"_k":index,"balances.rem_"+name:credit})

    require(len(p.event)==5,"Price event arity")
    chain.check("stores",yes,yes,*stores,
                *(x==y for x,y in zip(p.event,(4,p.clock,value,0,0))))
    allowed = chain.compose()
    domain = z.And(*interface)
    native = observations(project,"price_call",5,before,after,"authority",
                          z.And(domain,allowed),"Price.Works single invocation",
                          admission=(domain,allowed))
    contracts = [native]
    return dict(target="Cranks.Price.Works",scope=__doc__,
                selectors={"4":dict(source_sha256=digest,contracts=contracts)},
                contracts=contracts,formal_equivalence=False,
                regions=list(p.gates),arithmetic_cuts=sorted(p.values),
                assumptions=[
                    "Typed two-role loader, ownership, writable market, clock and checked-source semantics",
                    "Local Positions.Limits bounds, exact products and Euclidean divisions at the named cuts",
                    "Ordinary induction on the length of List.range' from the SMT base and append cases",
                    "Unreached arithmetic cuts can be extended by arbitrary typed projection values"],
                limitations=[
                    "Conditional source correspondence. Exact arithmetic at the named cuts and the induction principle remain external",
                    "Native projection compares admission and six stores. Funding balance checked in source and current_funding",
                    "No failure precedence, compiler, reachability, runtime or ELF theorem"])
