"""Accounts.SumsExact and the sum component of Headline.KeepsSane.

Check the three header equalities on the declared little-endian records.
Assume disjoint loaded records, stable writes, the selected row model
and the incoming zero margins of a flat slot for a claim. This does not
prove that all flat positions have zero margins after every operation or
that the remaining Sane clauses hold in every reachable history.
"""
from hashlib import sha256
import json
import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import TAGS
from current_equity import sums
from current_records import Opening
from rootbit_observations import observations
from source_claim import Claim, linear, promises
from source_search import Indexed, contract
from source_walk import parse, terminal


# Header offset, position offset relative to byte 136, terminal label.
COLUMNS = ((112,88,"locked"),(120,72,"mm"),(128,80,"im"))


def header(project,label,domain,slots,value):
    prior = z.Int("prior_header")
    require(len(slots)==8,"eight slots")
    return observations(project,"header_column",1,
        {"balances.key":z.IntVal(0),"balances.total":prior,
         **{"slot"+str(i):v for i,v in enumerate(slots)}},
        {"balances.total":value},None,z.And(domain,words(prior)),label)


def verify(project,history):
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    refs,contracts = {},[]
    cases = history["selectors"]
    touched = [tag for tag in TAGS if any(hi>112 for _,lo,hi in cases[str(tag)]["portfolio_write_ranges"])]
    require(touched==[5,10,11,12,13,15,17,23],"unexpected sum writer")
    def source(tag):
        k = str(tag)
        raw = (project/rows[k]["output"]).read_bytes()
        refs[k] = sha256(raw).hexdigest()
        require(refs[k]==cases[k]["source_sha256"],"sum binding "+k)
        return raw.decode("ascii")

    init = Opening(source(5))
    new = z.And(*init.domain,init.ok)
    for at,offset,name in COLUMNS:
        cells = [init.after["portfolio",136+i*96+offset,8] for i in range(8)]
        value = init.after["portfolio",at,8]
        prove("SumsExact creation "+name,new,z.And(value==0,*(v==0 for v in cells)))
        contracts.append(header(project,"creation "+name,new,cells,value))

    for tag in (10,12):
        _,tail = parse(source(tag),tag,count_closes=tag==12)
        outputs = {}
        bounds,ok,_,_ = terminal(tail,count_closes=tag==12,outputs=outputs)
        for _,offset,name in COLUMNS:
            cells = z.IntVector("column_"+str(136+offset),8)
            contracts.append(header(project,str(tag)+" "+name,z.And(bounds,ok),cells,outputs[name]))

    for tag in (11,15,23):
        lines = [s.strip() for s in source(tag).splitlines()]
        roles = ("taker","loser") if tag==15 else ("bid","ask")
        for i,name in enumerate(roles):
            # sums checks all three emitted loops and final stores.
            # Its symbolic addition is polymorphic in the eight cells.
            value,ok = sums(lines,i,name)
            cells = z.IntVector(name+"_locks",8)
            contracts.append(header(project,str(tag)+" "+name+" all three columns",ok,cells,value))

    clear = Indexed(source(13))
    dom = z.And(contract(clear)["domain"],clear.ok)
    for at,offset,name in COLUMNS:
        old = clear.before["portfolio",at,8]
        new = clear.after["portfolio",at,8]
        other = z.Int("other_seven")
        prove("SumsExact clear "+name,z.And(dom,other>=0,old==other+clear.original[offset]),
              z.And(clear.row[offset]==0,new==other))

    claim = Claim(source(17))
    _,effects,prod,ratio = promises(claim)
    x,y = z.Ints("header_product header_share")
    def read(expr):
        return linear(z.simplify(z.substitute(expr,(ratio,y),(prod,x))))
    dom = z.And(*claim.domain,read(claim.ok),x>=0,x<=MAX**2,y>=0,y<=MAX**2)
    prove("SumsExact claim erases a flat row",dom,z.And(claim.leg[1,1]==0,read(effects["Frame"]),
          *(dict(claim.clear)[offset]==0 for _,offset,_ in COLUMNS),
          *(read(claim.after["portfolio",at,8])==claim.before["portfolio",at,8]
            for at,_,_ in COLUMNS if ("portfolio",at,8) in claim.before)))
    require(all(role!="portfolio" or not 112<=at<136 for _,(role,at,_) in claim.stores),
            "claim touches the margin headers")
    return dict(scope=__doc__,targets=["Headline.KeepsSane","Headline.StaysSane"],writers=touched,
                source_sha256=refs,contracts=contracts,formal_equivalence=False,history_proved=False)
