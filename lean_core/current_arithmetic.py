"""Check the implicit unsigned bounds of the three generated OfferCall bodies.

Interpret every expression of the same checked tree as rb.bounded_paths.
Split at branches and use the interval hull as the inductive postcondition.
A declaration gets its range from its RHS, never from the requested type
alone. For guarded operations which exceed that range, use an SMT implication
over independent operands and the actual dominating predicate. Snapshot the
predicate at the branch and invalidate it on any subsequent write. The joint
cursor invariant is proved separately from the stable two-pass wire.
"""
import ast
from functools import lru_cache

import z3 as z
from rb.bounded_paths import typed_body, WIDTH
from rb.verify import COMPARE
from backing_invariants import require, MAX


@lru_cache(None)
def variables(node):
    if isinstance(node,ast.Call) and node.func.id in ("u64","u128"):
        return variables(node.args[0])
    if isinstance(node,ast.Attribute):
        return {ast.unparse(node)}
    if isinstance(node,ast.Name):
        return {node.id}
    if isinstance(node,ast.Constant):
        return set()
    return set().union(*(variables(c) for c in ast.iter_child_nodes(node)))


def field(node):
    return node.id if isinstance(node,ast.Name) else ast.unparse(node)


@lru_cache(None)
def valid(expr,domain,guards):
    env = {name:z.Int(name) for name,lo,hi in domain}
    def term(n):
        if isinstance(n,ast.Constant):
            return z.IntVal(n.value)
        if isinstance(n,(ast.Name,ast.Attribute)):
            return env[field(n)]
        if isinstance(n,ast.Call) and n.func.id in ("u64","u128"):
            return term(n.args[0])
        if isinstance(n,ast.BinOp):
            x,y = term(n.left),term(n.right)
            if isinstance(n.op,ast.Add):
                return x+y
            if isinstance(n.op,ast.Sub):
                return x-y
            if isinstance(n.op,ast.Mult):
                return x*y
            if isinstance(n.op,ast.Mod):
                return x%y
            if isinstance(n.op,ast.Div):
                return x/y
        raise ValueError("non-arithmetic term")
    def test(n):
        return COMPARE[type(n.ops[0])](term(n.left),term(n.comparators[0]))
    s = z.Solver()
    s.set(timeout=1500)
    for k,lo,hi in domain:
        s.add(env[k]>=lo,env[k]<=hi)
    for node,positive in guards:
        t = test(node)
        s.add(t if positive else z.Not(t))
    n,lo,hi = expr
    value = term(n)
    s.add(z.Or(value<lo,value>hi))
    return s.check()==z.unsat


def hull(a,b):
    return min(a[0],b[0]),max(a[1],b[1]),max(a[2],b[2])


def maxval(kind):
    return (1<<(8*WIDTH[kind]))-1


class Bounds:
    def __init__(self,tag,t):
        self.tag,self.limit = tag,t.group_size
        self.entry = {}
        for k in t.initial:
            if k.startswith("market[") and not k.startswith("market[0]"):
                continue
            name = k.replace("market[0].","market.")
            m = maxval(t.types[k])
            self.entry[name] = (0,m,m)
        self.lines = set()
        self.failures = {}
        self.count,self.cuts = 0,0
        self.identities = set()

    def checked(self,n,lo,hi,maximum,env,guards,minimum=0):
        self.count += 1
        self.lines.add(self.line)
        if lo<minimum or hi>maximum:
            names = variables(n)
            facts = tuple((k,b) for k,b in guards if variables(k)<=names)
            domain = tuple((k,*env[k][:2]) for k in sorted(names) if k in env)
            try:
                ok = valid((n,minimum,maximum),domain,facts)
            except (KeyError,ValueError):
                ok = False
            if not ok:
                self.failures.setdefault(self.line,(ast.unparse(n),lo,hi,minimum,maximum))
            else:
                self.identities.add(self.line)
        return max(minimum,lo),min(hi,maximum),maximum

    def value(self,n,env,guards):
        val = lambda n:self.value(n,env,guards)
        if isinstance(n,ast.Constant):
            return n.value,n.value,MAX if n.value<=MAX else 2**128-1
        if isinstance(n,(ast.Name,ast.Attribute)):
            return env[field(n)]
        if isinstance(n,ast.Call):
            name = n.func.id
            if name in ("u64","u128"):
                v = val(n.args[0])
                return self.checked(n,*v[:2],maxval(name),env,guards)
            if name in ("is_zero","key_matches","load8","load64"):
                val(n.args[1])
            if name in ("wire8","wire64"):
                val(n.args[0])
            hi = {"len":self.limit,"load8":255,"wire8":255,"is_zero":1,"key_matches":1,
                  "load64":MAX,"wire64":MAX,"key_word":MAX,"clock_slot":MAX,
                  "wire_len":MAX,"data_len":MAX}[name]
            return 0,hi,MAX
        a,b,l = val(n.left)
        c,d,r = val(n.right)
        m = max(l,r,MAX)
        if isinstance(n.op,ast.Add):
            low,high = a+c,b+d
        elif isinstance(n.op,ast.Mult):
            low,high = a*c,b*d
        elif isinstance(n.op,ast.Sub):
            low,high = a-d,b-c
        else:
            self.checked(n.right,c,d,m,env,guards,1)
            if isinstance(n.op,ast.Div):
                low,high = a//max(1,d),b//max(1,c)
            else:
                require(isinstance(n.op,ast.Mod),"unexpected arithmetic")
                low,high = 0,min(b,max(1,d)-1)
        return self.checked(n,low,high,m,env,guards)

    def assume(self,c,yes,env):
        # A direct bound on a live scalar is safe until its next write.
        if not isinstance(c.left,(ast.Name,ast.Attribute)):
            return
        k = field(c.left)
        y = c.comparators[0]
        if isinstance(y,ast.Call) and y.func.id in ("u64","u128") and isinstance(y.args[0],ast.Constant):
            y = y.args[0]
        if isinstance(y,ast.Constant):
            a = b = y.value
        elif isinstance(y,(ast.Name,ast.Attribute)):
            a,b,_ = env[field(y)]
        else:
            return
        lo,hi,m = env[k]
        op = type(c.ops[0])
        if not yes:
            op = {ast.Eq:ast.NotEq,ast.NotEq:ast.Eq,ast.Lt:ast.GtE,ast.GtE:ast.Lt,
                  ast.Gt:ast.LtE,ast.LtE:ast.Gt}[op]
        if op in (ast.Lt,ast.LtE,ast.Eq):
            hi = min(hi,b-int(op==ast.Lt))
        if op in (ast.Gt,ast.GtE,ast.Eq):
            lo = max(lo,a+int(op==ast.Gt))
        if op==ast.NotEq and a==b:
            lo += int(lo==a)
            hi -= int(hi==a)
        env[k] = lo,hi,m

    def block(self,rows,env,guards):
        visible = set(env)
        changed = set()
        for self.line,op,*args in rows:
            written = set()
            val = lambda n:self.value(n,env,guards)
            if op in ("if","require"):
                c = args[0]
                val(c.left)
                val(c.comparators[0])
                if op=="require":
                    guards = guards+[(c,True)]
                    self.assume(c,True,env)
                    continue
                yes,no = dict(env),dict(env)
                self.assume(c,True,yes)
                self.assume(c,False,no)
                written = self.block(args[1],yes,guards+[(c,True)])|self.block(args[2],no,guards+[(c,False)])
                for k in written:
                    env[k] = hull(yes[k],no[k])
            elif op=="for":
                idx,stop,limit,body = args
                for i in range(self.limit if stop else limit):
                    local = dict(env)
                    local[idx] = i,i,MAX
                    if stop:
                        local.update((k,v) for k,v in self.entry.items() if k.startswith("market."))
                    dirty = self.block(body,local,guards)
                    if stop:
                        dirty = {k for k in dirty if not k.startswith("market.")}
                    for k in dirty:
                        env[k] = hull(env[k],local[k]) if stop else local[k]
                    guards = [(c,b) for c,b in guards if not (variables(c)&dirty)]
                    written.update(dirty)
            elif op in ("let","var","set"):
                name,kind,n = args
                if name in ("touched0","touched1","weight") and op=="set":
                    # The preceding enabled orders are a prefix of at most
                    # seven digits. Re-established from the wire on each fill.
                    env["weight"] = 1,16**7,MAX
                    if name!="weight":
                        env[name] = 0,16**7-1,MAX
                    self.cuts += 1
                a,b,m = val(n)
                target = maxval(kind) if kind else env[name][2]
                env[name] = self.checked(n,a,b,target,env,guards)
                if op=="set":
                    written.add(name)
            elif op=="store64":
                val(args[1])
                val(args[2])
            else:
                require(op=="invoke","unexpected action "+op)
                for k in self.entry:
                    if k.startswith("context.") and k!="context.key":
                        env[k] = self.entry[k]
                        written.add(k)
            if written:
                guards = [(c,b) for c,b in guards if not (variables(c)&written)]
                changed.update(written)
        return changed & visible


def verify(tag,t,source):
    bounds = Bounds(tag,t)
    bounds.block(typed_body(source),bounds.entry.copy(),[])
    print("Checked arithmetic",tag,bounds.count,"guard implications",len(bounds.identities),
          "unresolved",len(bounds.failures),flush=True)
    for line,problem in sorted(bounds.failures.items()):
        print("Implicit",tag,line,problem,flush=True)
    require(not bounds.failures and bounds.cuts==48,"unproved implicit arithmetic "+str(tag))
    return dict(expressions=bounds.count,lines=sorted(bounds.lines),guarded=sorted(bounds.identities),
                ordered_cursor_uses=bounds.cuts)
