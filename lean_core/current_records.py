"""Decode the linked Rootbit sources for the fixed record operations.

Checks are on typed calls, with the declared account loader, a clock read,
disjoint physical account slices, zero_tail and the terminal close primitive.
The solver checks both directions of admission and the specified data effects.
A successful close consumes the source and updates only the recipient's
lamports by definition of the primitive. No proof of compilation or history.
"""
import ast
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require
from current_core import UPSTREAM, CURRENT_COMPILER, verify_image
from reify_exit import CLOSES
from rootbit_observations import observations
from source_close import Close
from source_market import CheckedSource

P = "portfolio"
M = "market"
PFLO = int.from_bytes(b"PFLO", "little")
MKTP = int.from_bytes(b"MKTP", "little")


class Opening(CheckedSource):
    """Expose the prefix check and zero_tail on all 832 bytes after the owner."""
    def __init__(self, source):
        header = next(s for s in source.splitlines() if s.startswith("account portfolio "))
        require(header.startswith("account portfolio signer mut owned prefix ") and
                source.count("zero_tail(portfolio)") == 1, "creation layout")
        self.length = z.Int("portfolio_length")
        explicit = header.replace(" prefix ", " ") + " body:opaque832"
        super().__init__(source.replace(header, explicit).replace("zero_tail(portfolio)",
            "for j in 0..104\n    store64(portfolio.body, j * 8, 0)\ndone"))
        require(self.regions["portfolio.body"] == (P,72,832), "unexpected zero_tail range")
        self.domain.append(z.And(self.length >= 0,self.length <= MAX))

    def read(self, node):
        if isinstance(node, ast.Call) and ast.unparse(node) == "data_len(portfolio)":
            return self.length
        return super().read(node)


def typed(p, tag, roles):
    require(p.roles == roles and p.size == 1, "record ABI " + str(tag))
    return z.And(*p.domain, p.ix[0,1] == tag,
                 z.Distinct(*(v["key"] for v in p.meta.values())) if len(p.meta) > 1 else z.BoolVal(True))


def update(p, domain, allowed, expected, label):
    require(set(expected) == p.written, label + " write set")
    frame = z.And(*(v == expected.get(k, p.before[k]) for k,v in p.after.items()))
    prove(label+" admission", domain, p.ok == allowed)
    prove(label+" effect", z.And(domain,p.ok), frame)


def projection(project, p, domain, program, count, fields, extra, signer=None, signed_record=False):
    def observed(data):
        return {"balances."+name: data[loc] for name,loc in fields.items()}
    role = M if program=="wind_down" else P
    extra.update({"record_marker":p.before[role,0,4],"record_rent":p.meta[role]["lamports"]})
    return observations(project, program, count, {**extra, **observed(p.before)}, observed(p.after),
                        signer, z.And(domain,p.ok), program, signed_record=signed_record,
                        admission=(domain,p.ok))


def create(project, source):
    p = Opening(source)
    domain = typed(p, 5, [("dex",("owned",),80),(P,("signer","mut","owned"),904),
                          ("owner",("signer",),0)])
    allowed = z.And(p.meta["dex"]["lamports"] > 0, p.before["dex",0,4] == int.from_bytes(b"PDEX","little"),
                    p.meta[P]["lamports"] > 0, p.length == 904, p.before[P,0,4] == 0)
    expected = {k: 0 for k in p.before if k[0] == P}
    expected[P,0,4] = PFLO
    expected[P,8,32] = p.meta["dex"]["key"]
    expected[P,40,32] = p.meta["owner"]["key"]
    update(p,domain,allowed,expected,"Cranks.NewPfl")
    return projection(project,p,domain,"open_portfolio",8,
        {"dex":(P,8,32),"trader":(P,40,32),"capital":(P,104,8),"locked":(P,112,8),
         "maintenance":(P,120,8),"initial":(P,128,8)},
        {"dex_marker":p.before["dex",0,4],"dex_rent":p.meta["dex"]["lamports"],
         "record_length":p.length,"exchange":p.meta["dex"]["key"],"balances.key":p.meta[P]["key"],
         "beneficiary.key":p.meta["owner"]["key"]},"beneficiary",True)


def choose(project, source):
    p = CheckedSource(source)
    domain = typed(p,22,[(P,("mut","owned"),904),("authority",("signer",),0),("context",(),0)])
    allowed = z.And(p.meta[P]["lamports"] > 0, p.before[P,0,4] == PFLO,
                    p.before[P,40,32] == p.meta["authority"]["key"])
    update(p,domain,allowed,{(P,72,32):p.meta["context"]["key"]},"OwnerOps.Matcher")
    return projection(project,p,domain,"matcher_choice",3,
        {"trader":(P,40,32),"matcher":(P,72,32)},
        {"selected":p.meta["context"]["key"],"authority.key":p.meta["authority"]["key"],
         "balances.key":p.meta[P]["key"]},"authority")


def wind(project, source):
    p = CheckedSource(source)
    domain = typed(p,14,[(M,("mut","owned"),472)])
    allowed = z.And(p.meta[M]["lamports"] > 0, p.before[M,0,4] == MKTP, p.before[M,4,1] == 0,
                    p.before[M,288,8]+p.before[M,264,8] < p.clock)
    update(p,domain,allowed,{(M,4,1):1,(M,456,8):p.clock},"Cranks.WindDown")
    return projection(project,p,domain,"wind_down",3,
        {"status":(M,4,1),"last_slot":(M,288,8),"max_age":(M,264,8),"wind_down_slot":(M,456,8)},
        {"slot":p.clock,"balances.key":p.meta[M]["key"]})


def close(project, source, tag):
    p = Close(source, bounty=tag==27)
    src, dst, width, marker = ((M,"destination",472,MKTP) if tag==26 else (P,"beneficiary",904,PFLO))
    domain = typed(p,tag,[(src,("mut","owned"),width),
                         (dst,("signer","mut") if tag==19 else ("mut",),0)])
    authority = {19:(P,40,32),26:(M,176,32),27:(P,4,1)}[tag]
    require((p.debit,p.credit,p.public,p.refs[p.authority]) == (src,dst,tag!=19,authority)
            and not p.written, "close address")
    rent, old = p.meta[src]["lamports"], p.meta[dst]["lamports"]
    tests = [rent > 0, p.before[src,0,4] == marker, old + rent <= MAX]
    if tag == 27:
        # All four bytes are required to encode exactly 1 in little endian.
        tests.append(sum(p.before[P,4+i,1] * (256**i) for i in range(4)) == 1)
    else:
        tests.append(p.before[authority] == p.meta[dst]["key"])
    if tag == 26:
        tests.append(p.before[M,4,1] == 2)
        empty = (352,376,360,368,392,400)
    else:
        empty = (104,112,120,128)
        tests.extend(p.bytes[P,136+96*i] == 0 for i in range(8))
    tests.extend(p.before[src,at,8] == 0 for at in empty)
    prove("Close "+str(tag)+" admission", domain, p.ok == z.And(*tests))
    terms = {"rent":rent,"balances.refund":old,"balances.key":p.meta[dst]["key"],
             "record_marker":p.before[src,0,4],"source_key":p.meta[src]["key"]}
    names = ("legs","gains","pool","cross","buffer","rewards") if tag==26 else (
             "capital","locked","maintenance","initial")
    terms.update({n:p.before[src,at,8] for n,at in zip(names,empty,strict=True)})
    if tag!=27:
        terms["recipient"] = p.before[authority]
    else:
        terms["bankrupt"] = sum(p.before[P,4+i,1]*(256**i) for i in range(4))
    if tag==26:
        terms["status"] = p.before[M,4,1]
    else:
        terms.update({"active"+str(i):p.bytes[P,136+96*i] for i in range(8)})
    name = {19:"close_rent",26:"close_market_rent",27:"close_emptied_rent"}[tag]
    return observations(project,name,2 if tag==19 else 1,terms,{"balances.refund":p.credit_after},
                        None,z.And(domain,p.ok),"Close "+str(tag),
                        signed_record=tag==19,admission=(domain,p.ok))


def verify(project):
    meta = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(meta, (project/"program.elf").read_bytes())
    require(meta["reference"] == UPSTREAM and meta["compiler"] == CURRENT_COMPILER, "record build")
    records = {5:("new_portfolio.root",create),14:("start_wind_down.root",wind),22:("set_matcher.root",choose)}
    report = {}
    for tag in (5,14,19,22,26,27):
        key = str(tag)
        linked = key in CLOSES
        name = CLOSES[key][1] if linked else records[tag][0]
        row = rows[key]
        raw = (project/name).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and row["linked_only"] == linked and row["output"] == name and
                row["source_sha256"] == meta["bindings"][key]["source"] == digest, "record binding "+key)
        source = raw.decode("ascii")
        contract = close(project,source,tag) if linked else records[tag][1](project,source)
        report[key] = dict(source_sha256=digest, contract=contract)
    return dict(scope=__doc__, selectors=report, formal_equivalence=False)
