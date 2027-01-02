"""One-step price authority for an arbitrary continuing Core market.

Assume decoded checked operations, disjoint account regions, correct record
sizes, checked field and tail stores, the terminal close semantics and Solana
isolation of program-owned data. Failed calls roll back, time and deletion of
other accounts preserve the record, and external programs cannot change it.
This checks the local case split, not the implementation of EntryStep, the
compiler, arbitrary CPIs, or a history theorem for the executable.
"""
import ast
from hashlib import sha256
import json
import re

import z3 as z
from rb import ir
from rb.language import Program, SIZES, expression

from backing_invariants import prove, require, words
from current_core import TAGS, CURRENT_COMPILER, UPSTREAM, verify_image
from rootbit_observations import observations
from source_price import Price, required

OFFSETS = {"mark":280, "last_slot":288, "long_k":304, "short_k":312}
AUDIT = "Percolator/Core/Audit/Never.lean"


def required_before_writes(source, guard):
    """An unconditional guard in the straight-line entry prefix."""
    for raw in source.splitlines():
        line = raw.partition("#")[0].strip()
        if line == guard:
            return True
        if line and not line.startswith(("program ", "checked ", "input ", "account ",
                                         "callee ", "require ", "let ", "var ", "pda ")):
            return False
    return False


def target_region(lhs, accounts):
    """Return a whole possible destination region, including dynamic indices."""
    if isinstance(lhs, ast.Name):
        return None
    if isinstance(lhs, ast.Call):
        require(isinstance(lhs.func,ast.Name) and lhs.func.id in ("__rbi_store8","__rbi_store64")
                and len(lhs.args) == 2, "unsupported indirect write "+ast.unparse(lhs))
        lhs = lhs.args[0]
        if isinstance(lhs, ast.Call):
            require(isinstance(lhs.func,ast.Name) and lhs.func.id == "tail" and len(lhs.args)==1
                    and isinstance(lhs.args[0],ast.Name), "unsupported tail")
            role = accounts[lhs.args[0].id]
            require("prefix" in role.flags, "unexpected tail base")
            return role,role.minimum,None
    require(isinstance(lhs,ast.Attribute) and isinstance(lhs.value,ast.Name),
            "unknown destination "+ast.unparse(lhs))
    role = accounts[lhs.value.id]
    off, kind = role.fields[lhs.attr]
    width = int(kind[6:]) if kind.startswith("opaque") else SIZES[kind]
    # The account data follows the 88 bytes of runtime metadata.
    start = off - 88
    require(start >= 0 and width > 0, "invalid range")
    return role,start,start+width


def frame(source,tag):
    program = Program(ir.encode_typed(source)[0])
    require(program.checked_integers, "checked source")
    roles = {**program.accounts, **program.group}
    writes, hits, close, calls, vaults = set(),set(),[],0,[]
    dex, portfolio = set(),set()
    for line,row in program.body:
        op = row[0]
        if op in ("let","var","require","if","else","end","for","done","break","accept",
                  "__rbi_lookup","__rbi_endlookup","__rbi_log64","__rbi_call","validate_pda"):
            continue
        if op == "invoke":
            # System, token and the external matcher do not own Core data.
            calls += 1
            continue
        if op == "create_pda":
            # The existing InitDex proof checks the fresh system-owned vault
            # and the 165-byte token layout. Neither is an existing market.
            require(tag == 0 and len(row) == 2 and isinstance(row[1],ast.Call)
                    and [ast.unparse(x) for x in row[1].args] ==
                    ["payer","vault","system","classic","mint","vault"], "unexpected creation")
            vaults.append("vault")
            continue
        if op == "close":
            require(tag in (19,26,27) and len(row)==2 and isinstance(row[1],ast.Call)
                    and len(row[1].args)==3, "unexpected close")
            src, dst, _ = row[1].args
            require(isinstance(src,ast.Name) and isinstance(dst,ast.Name)
                    and roles[src.id].size == (472 if tag == 26 else 904)
                    and dst.id == ("destination" if tag == 26 else "beneficiary"),"terminal close")
            close.append(src.id)
            continue
        if op == "__rbi_zero_tail":
            require(tag == 5 and row[1] == "portfolio", "unexpected zero_tail")
            role = roles[row[1]]
            span = role,role.minimum,None
        else:
            require("=" in row, (tag,line,"unsupported effect",op))
            span = target_region(expression(row[:row.index("=")]),roles)
        if span is None:
            continue
        role, start, end = span
        if "prefix" in role.flags:
            require(required_before_writes(source,"require data_len("+role.name+") == 904 else 32"),
                    (tag,role.name,"unresolved prefix"))
            portfolio.add((role.name,start,904 if end is None else end))
            continue
        require(role.size is not None and "grow" not in role.flags and end is not None
                and end <= role.size, (tag,role.name,"unresolved data size"))
        if role.size == 80:
            dex.add((role.name,start,end))
        elif role.size == 904:
            portfolio.add((role.name,start,end))
        if role.size != 472:
            continue
        writes.add((role.name,start,end))
        for field, at in OFFSETS.items():
            if start < at+8 and end > at:
                hits.add((role.name,field))
    terminal = {19:["portfolio"],26:["market"],27:["portfolio"]}.get(tag,[])
    require(close == terminal and vaults == (["vault"] if tag == 0 else []), (tag,close,vaults))
    # A closed market is absent afterwards. An opened market had the zero
    # marker beforehand, so it cannot be the continuing market in Never.
    if tag in (2,4):
        require(hits == {("market",k) for k in OFFSETS}, (tag,hits))
        if tag == 2:
            require(required_before_writes(source,"require market.magic == 0 else 33"),
                    "creation must reject a live MKTP")
    else:
        require(not hits, (tag,"unexpected price write",hits))
    return dict(market_write_ranges=sorted(writes), protected_fields=sorted(hits),
                dex_write_ranges=sorted(dex), portfolio_write_ranges=sorted(portfolio),
                closed=close, created_token_vaults=vaults, external_calls=calls)


def proof(project,source):
    # Price's prefix is a necessary condition of success. Leave the two
    # resulting index words arbitrary, since the promise does not specify
    # how the price or funding is calculated.
    p = Price(source)
    prove("Never oracle authorization prefix", z.And(*p.domain), p.prefix == required(p))
    before = {"balances."+k:p.before["market",at,8] for k,at in OFFSETS.items()}
    signed = z.And(p.signed, p.before["market",48,32] == p.meta["authority"]["key"])
    long_k, short_k = z.Ints("next_long_index next_short_index")
    after = {"balances.mark":p.after_word(280), "balances.last_slot":p.after_word(288),
             "balances.long_k":long_k, "balances.short_k":short_k}
    status = p.before["market",4,1]
    fields = {"balances.key":p.meta["market"]["key"], "status":status,
              "oracle_signed":z.If(signed,1,0), "tag":p.ix[0,1],
              "price":after["balances.mark"], "slot":after["balances.last_slot"],
              "index_long":long_k, "index_short":short_k, **before}
    domain = z.And(*p.domain, words(long_k,short_k))
    authorized = z.And(domain,p.prefix)
    prove("Never changed prices require active signed update", authorized,
          z.And(signed,status==0,p.ix[0,1]==4))
    update = observations(project,"price_authority",0,{**fields,"writes_price":z.IntVal(1)},
                          after,None,authorized,"Never oracle update")
    # Arbitrary tag and record, including a different market during a price
    # call. No signer or active-market restriction for this alternative.
    same = observations(project,"price_authority",0,{**fields,"writes_price":z.IntVal(0)},
                        before,None,domain,"Never preserved price")
    paths = update["verification"]["accepting_paths"]
    require(sorted(len(path["proofs"]) for path in paths) == [3,4], "both alternatives must be checked")
    return [same,update]


def verify(project,lean):
    build = json.loads((project/"build.json").read_bytes())
    verify_image(build,(project/"program.elf").read_bytes())
    require(build["reference"] == UPSTREAM and build["compiler"] == CURRENT_COMPILER,"price build")
    audit = (lean/AUDIT).read_bytes()
    require(b"def PricesMoveOnlyInAPriceUpdate : Prop" in audit,"missing Never 8")
    market = (lean/"Percolator/Records.lean").read_text().split('svm_struct Market marker "MKTP"',1)[1]
    for name,kind,at in (("status","u8",4),("oracleAuth","pubkey",48),("markPrice","u64",280),
                         ("lastOracleSlot","u64",288),("kLong","u64",304),("kShort","u64",312)):
        require(re.search(r"\|\s*"+name+r"\s*:\s*"+kind+r"\s*@\s*"+str(at)+r"\b",market),name)
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    cases, failures = {}, []
    for tag in TAGS:
        key = str(tag)
        row = inventory[key]
        raw = (project/row["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(row["generated"] and digest == row["source_sha256"] ==
                build["bindings"][key]["source"],"price source "+key)
        source = raw.decode("ascii")
        try:
            cases[key] = dict(source_sha256=digest,**frame(source,tag))
        except Exception as error:
            error.add_note("frame selector "+key)
            failures.append(error)
        if tag == 4:
            contracts = proof(project,source)
    if failures:
        raise ExceptionGroup("price write checks",failures)
    report = dict(reference=UPSTREAM, compiler=CURRENT_COMPILER, scope=__doc__, selectors=cases,
                  audit=AUDIT, audit_sha256=sha256(audit).hexdigest(), contracts=contracts,
                  target="Never.PricesMoveOnlyInAPriceUpdate", history_proved=False,
                  formal_equivalence=False)
    (project/"current-price-history.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Never.PricesMoveOnlyInAPriceUpdate local frames",len(cases),"selectors")
    return report
