"""Resolved-market clause of Never.CountsAreExact, cases 16 and 17.

The pool is emptied only after the last claim or an empty resolution.
Use the exact Euclidean quotient from source_claim with its checked
product and the same decoded accounts, loader and execution assumptions
as current_resolve and current_claims. No claim about other transitions,
global position enumeration, or reachability is made here.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from current_resolve import Resolve, M as RESOLVE
from rootbit_observations import observations
from source_claim import Claim, M as CLAIM, linear, promises


def preservation():
    pool,total,n,d,gain,pay = z.Reals("pool total num den gain pay")
    def covered(t,p):
        return z.And(n<=d,t*n<=p*d)
    prove("Covered on resolution", z.And(pool>=0,total>=0,d==total,n==z.If(pool<total,pool,total)),
          covered(total,z.If(total==0,0,pool)), "QF_NRA")
    # For d>0 the Euclidean remainder is in [0,d). Dropping the
    # upper bound only enlarges the domain of the preservation proof.
    floor_bound = z.If(d==0,pay==0,pay*d<=gain*n)
    prove("Covered after claim",z.And(0<=gain,gain<=total,0<=pay,pay<=pool,
          n>=0,covered(total,pool),floor_bound),
          z.And(pay<=gain,covered(total-gain,z.If(total==gain,0,pool-pay))),"QF_NRA")


def bind(project,tag,p,role,key,gain,pay,accepted,read):
    fields = {"pool":360, "gains":376, "numerator":408, "denominator":416}
    def view(record):
        return {"balances."+name:read(record[role,at,8]) for name,at in fields.items()}
    # Headline 4e. The old authority is four little-endian words.
    has_key = z.Or(*(p.before[role,at,8]!=0 for at in range(112,144,8)))
    cross = (role,368,8)
    prove("CrossMarginBufferStays resolved "+str(tag),z.And(accepted,has_key),
          read(p.after[cross])>=p.before[cross])
    old,new = view(p.before),view(p.after)
    pool,gains,n,d = (old["balances."+k] for k in fields)
    if tag==16:
        n,d = z.If(pool<gains,pool,gains),gains
    # These equalities give precisely the output arguments of covered().
    prove("Covered source fields "+str(tag),accepted,
          z.And(read(p.after[role,4,1])==2,new["balances.numerator"]==n,
                new["balances.denominator"]==d,new["balances.gains"]==gains-gain,
                new["balances.pool"]==z.If(gains==gain,0,pool-pay),gain<=gains,pay<=pool))
    # On 17 the two inequalities follow from Covered and the floor bound.
    domain = z.And(accepted,n<=d,pay<=gain)
    return observations(project,"covered_ratio",3,
        {"action":p.ix[0,1],"gain":gain,"paid":pay,"balances.key":key,**old},
        new,None,domain,"Resolve.Covered "+str(tag))


def verify(project):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"]==UPSTREAM and build["compiler"]==CURRENT_COMPILER,"covered build")
    digests = {}
    def source(tag,name):
        raw = (project/name).read_bytes()
        row = rows[tag]
        digests[tag] = sha256(raw).hexdigest()
        require(row["output"]==name and row["generated"] and
                digests[tag]==row["source_sha256"]==build["bindings"][tag]["source"],"covered "+tag)
        return raw.decode("ascii")

    preservation()
    r = Resolve(source("16","resolve_market.root"))
    key = r.symbol("covered_market_key",32)
    zero = z.IntVal(0)
    first = bind(project,16,r,RESOLVE,key,zero,zero,z.And(*r.domain,r.ok),lambda x:x)
    c = Claim(source("17","claim_resolved.root"))
    _,_,product,ratio = promises(c)
    wide,q = z.Ints("covered_wide covered_quotient")
    def read(expr):
        return linear(z.simplify(z.substitute(expr,(ratio,q),(product,wide))))
    gain = c.leg[64,8]
    paid = z.If(c.before[CLAIM,416,8]==0,0,q)
    accepted = z.And(*c.domain,0<=wide,wide<=MAX**2,0<=q,q<=MAX**2,read(c.ok))
    prove("Covered uses generated quotient",accepted,read(c.env["pay"])==paid)
    last = bind(project,17,c,CLAIM,c.meta[CLAIM]["key"],gain,paid,accepted,read)
    return dict(scope=__doc__,targets=["Never.CountsAreExact","Headline.CrossMarginBufferFallsOnlyByItsKey"],
                source_sha256=digests,
                contracts=[first,last],formal_equivalence=False)
