"""Independent checked-source proof for the generated 9, 21 and 25 routes.

Pass the CLI project directory containing inventory.json. This reads the
actual separate generated handlers, never the combined control source.

Assumptions: seven distinct roles, a readable tag and u64, fixed record
sizes, ownership and writable flags as declared, local setup and compute.
The authority signature is symbolic. Check PDA and payload operands before
assuming a valid stored PDA and classic SPL TransferChecked success under
VaultReady. For balance movement assume ordinary funded accounts and SPL's
transfer semantics. No proof of the loader, compiler, ELF, token program,
wrapped SOL, chain reachability or the upstream history theorem is implied.
"""
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from source_market import CheckedSource, ID, MAX, fits, prove, require
from backing_invariants import least, products

# Percolator/Records.lean: key offset, pot offset
POTS = {21: (80,400), 9: (112,368), 25: (144,392)}
SPL = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"


class Payout(CheckedSource):
    """Use the scalar source evaluator and disjoint physical record slices.

    Only scalar temporaries can be changed inside branches. The sole record
    effect is an unconditional market store. Every unknown form fails closed.
    """
    def __init__(self, source):
        from rb import ir
        require(ir.encode_typed(source)[0], "no typed IR")
        lines = [s for line in source.splitlines() if (s := line.split("#", 1)[0].strip())]
        require(re.fullmatch("program " + ID, lines[0]) and lines[1] == "checked integers"
                and re.fullmatch("input tag:u8 (asked|amount):u64", lines[2]), "header")
        self.env, self.ix, self.refs, self.regions = {}, {}, {}, {}
        self.domain, self.constraints, self.roles = [], [], []
        self.meta, self.before, self.written = {}, {}, set()
        self.products = []
        self.record("", lines[2].split()[1:])
        for line in lines[3:9]:
            decl, role, *fields = line.split()
            require(decl == "account" and role not in self.meta, line)
            flags = []
            while fields and ":" not in fields[0]:
                flags.append(fields.pop(0))
            self.meta[role] = {k: self.symbol(role+"."+k,w) for k,w in (("key",32),("lamports",8))}
            self.roles.append((role, tuple(flags), self.record(role, fields)))
        require(self.roles == [
            ("dex", ("owned",), 80), ("market", ("mut","owned"), 472),
            ("authority", ("signer",), 0), ("destination", ("mut",), 0),
            ("mint", (), 0), ("vault", ("mut",), 0)], "payout ABI")
        self.domain.append(z.Distinct(*(v["key"] for v in self.meta.values())))
        require(lines[9] == f'callee spl "{SPL}"', "classic SPL required")
        self.after = self.before.copy()
        self.path = z.BoolVal(True)
        self.signed = z.Bool("authority_signed")
        self.guard(self.signed)
        mutable = set()
        branch = None
        for line in lines[10:-3]:
            if line.startswith("if "):
                require(branch is None, "nested branch")
                self.path = self.expr(line[3:])
                require(z.is_bool(self.path), line)
                branch = "then"
            elif line == "else":
                require(branch == "then", line)
                self.path, branch = z.Not(self.path), "else"
            elif line == "end":
                require(branch, line)
                branch, self.path = None, z.BoolVal(True)
            elif m := re.fullmatch(r"require (.+) else \d+", line):
                self.guard(self.expr(m[1]))
            elif m := re.fullmatch(fr"(let|var) ({ID}):(u64|u128) = (.+)", line):
                require(branch is None and m[2] not in self.env, line)
                if m[3] == "u128":
                    require(m[1] == "let", line)
                    value = self.wide(m[4])
                else:
                    value = self.expr(m[4])
                    self.guard(fits(value, 8))
                    if m[1] == "var":
                        mutable.add(m[2])
                self.env[m[2]] = value
            elif m := re.fullmatch(fr"({ID}) = (.+)", line):
                require(m[1] in mutable, line)
                value = self.expr(m[2])
                self.guard(fits(value, 8))
                self.env[m[1]] = z.If(self.path, value, self.env[m[1]])
            elif m := re.fullmatch(fr"(market\.{ID}) = (.+)", line):
                require(branch is None, line)
                self.store(self.refs[m[1]], self.expr(m[2]))
            else:
                raise ValueError("unsupported payout statement: " + line)
        require(branch is None and lines[-1] == "accept", "exit")
        call = re.fullmatch(
            r'invoke\(spl,\[(.+),sign_with\((\w+), \["(\w+)", (\w+\.key), explicit_bump\((\w+\.\w+)\)\]\)\],'
            r'\[u8\((.+)\),u64\((.+)\),u8\((.+)\)\]\)', lines[-3])
        log = re.fullmatch(r"log64\((.+)\)", lines[-2])
        require(call and log, "one signed transfer followed by one log")
        self.metas = (call[1],call[2],call[3])
        self.seed_key, self.bump = self.expr(call[4]), self.expr(call[5])
        self.payload = tuple(self.expr(call[i]) for i in (6,7,8))
        self.event = tuple(self.expr(v.strip()) for v in log[1].split(","))
        for val, width in zip(self.payload+self.event, (1,8,1,8,8,8,8,8), strict=True):
            self.guard(fits(val,width))
        self.ok = z.And(*self.constraints)

    def read(self, node):
        if isinstance(node, ast.Call):
            require(isinstance(node.func, ast.Name) and not node.keywords, "call")
            if node.func.id == "u128":
                require(len(node.args) == 1, "cast")
                val = self.read(node.args[0])
                self.guard(fits(val,16))
                return val
            require(node.func.id in ("is_zero","u64","u8"), node.func.id)
        if isinstance(node, ast.BinOp):
            require(isinstance(node.op, (ast.Sub,ast.Add)), "unexpected scalar arithmetic")
        return super().read(node)

    def wide(self, text):
        """Record operands for separate universal checks before abstraction."""
        m = re.fullmatch(r"\(u128\(([\w.]+)\) \* u128\(([\w.]+)\)(?: \+ (\d+))?\) / (\d+)", text)
        require(m and 0 < int(m[4]) <= MAX, text)
        a,b = self.expr(m[1]),self.expr(m[2])
        product = z.Int(f"product_{len(self.products)}")
        self.products.append((product, a, b, z.And(*self.constraints)))
        self.guard(fits(a,8))
        self.guard(fits(b,8))
        total = product + int(m[3] or 0)
        self.guard(fits(product,16))
        self.guard(fits(total,16))
        return total / int(m[4])


def policy(p, op, held, amount, *, full_buffer_if_uncleared=False):
    """Audit/Positions and Audit/PotPayout, with exact natural-number division.

    A fresh product is a relaxation, never a free choice needed for success.
    Prove both operands match the mathematical product wherever it executes.
    The separate real-arithmetic lemma in products() proves the bounds and
    monotonicity for all possible concrete instantiations. For the buffer,
    leave the second product unbounded if openWorth exceeds a word.
    """
    m = lambda at,w=8: p.before["market",at,w]
    if op == 21:
        require(not p.products, "unexpected wide reward arithmetic")
        return [], z.BoolVal(True), []
    (x,_,_,_), (y,_,_,_) = p.products
    left = z.If(amount <= held, held-amount, 0)
    bounds = [0 <= x, x <= MAX**2, 0 <= y]
    if op == 9:
        rate, cash, gains, lent = m(6,2), m(360), m(376), m(384)
        inputs = [(least(held+lent,MAX), rate), (least(left+lent,MAX), rate)]
        bounds.append(y <= x)
        def funds(capital, product):
            available = product / 10000 - lent
            return cash + least(capital, z.If(available < 0, 0, available))
        before, after = funds(held,x), funds(left,y)
        permitted = z.And(before <= MAX, x / 10000 <= MAX,
                          z.Or(m(4,1) == 2, least(gains,before) <= after))
    else:
        side = z.If(m(320) >= m(328), m(320), m(328))
        worth = -((-x) / 1_000_000)
        ask = -((-y) / 10_000)
        if full_buffer_if_uncleared:
            # Positions.bankruptcyBufferAsks after #481. Use the upstream
            # minimum, independently of how the generated branch rejects.
            uncleared = z.Or(z.And(m(320) == 0, m(336) != 0),
                             z.And(m(328) == 0, m(344) != 0))
            ask = z.If(uncleared, held, ask)
        inputs = [(side, m(280)), (worth, m(464))]
        bounds.append(z.Implies(worth <= MAX, y <= MAX**2))
        permitted = z.And(worth <= MAX, ask <= left)
    return bounds, permitted, inputs


def specification(p, op, *, full_buffer_if_uncleared=False):
    key_at, pot_at = POTS[op]
    k = ("market",pot_at,8)
    held = p.before[k]
    tag, asked = p.ix[0,1], p.ix[1,8]
    amount = z.If(asked == 0, held, asked) if op == 21 else asked
    bounds, backing, inputs = policy(p, op, held, amount,
                                      full_buffer_if_uncleared=full_buffer_if_uncleared)
    key = p.before["market",key_at,32]
    allowed = z.And(tag == op, p.signed,
        *(p.meta[r]["lamports"] > 0 for r in ("dex","market","destination","vault")),
        p.before["dex",0,4] == int.from_bytes(b"PDEX","little"),
        p.before["market",0,4] == int.from_bytes(b"MKTP","little"),
        p.before["market",16,32] == p.meta["dex"]["key"],
        key != 0, key == p.meta["authority"]["key"],
        p.before["dex",8,32] == p.meta["mint"]["key"],
        p.before["dex",40,32] == p.meta["vault"]["key"],
        amount > 0, amount <= held, backing)
    frame = z.And(p.written == {k}, *(v == p.before[loc] for loc,v in p.after.items() if loc != k))
    effect = z.And(p.after[k] == held - amount, fits(p.after[k],8))
    code, qty, decimals = p.payload
    pays = z.And(p.metas == ("write(vault),read(mint),write(destination)", "vault", "dvlt"),
                 p.seed_key == p.meta["dex"]["key"], p.bump == p.before["dex",4,1],
                 code == 12, qty == amount, decimals == p.before["dex",5,1])
    event = z.And(*(a == b for a,b in zip(p.event,(op,amount,0,0,0),strict=True)))
    claims = {"OnlyThisPotPays":effect, "frame":frame, "PaysOut":pays, "event":event}
    return z.And(*p.domain, *bounds), allowed, claims, inputs, amount


def concrete(p, op, asked, short=False):
    """Pin every non-linear operand and product to actual consistent values."""
    m = lambda at,w=8: p.before["market",at,w]
    fixed = [p.ix[0,1] == op, p.ix[1,8] == asked]
    if op == 21:
        fixed += [m(400) == 27]
    elif op == 9:
        fixed += [m(368) == 27, m(384) == 3, m(360) == 2, m(376) == 9, m(6,2) == 5000,
                  m(4,1) == 0, p.products[0][0] == 30*5000, p.products[1][0] == (30-asked)*5000]
    else:
        fixed += [m(392) == (11 if short else 12), m(320) == 2, m(328) == 1,
                  m(280) == 1_000_001, m(464) == 4000,
                  p.products[0][0] == 2_000_002, p.products[1][0] == 3*4000]
    return z.And(*fixed)


def witness(label, *facts):
    s = z.SolverFor("QF_LIA")
    s.set(timeout=10000)
    s.add(*facts)
    require(s.check() == z.sat, "missing concrete witness: " + label)
    print(label, "asked", s.model().eval(z.Int("ix_1")))


def controls(source, op, *, full_buffer_if_uncleared=False):
    field = {9:"insurance", 21:"rewards", 25:"buffer"}[op]
    key = {9:"insurance_key", 21:"reward_key", 25:"buffer_key"}[op]
    rhs = "market.rewards - amount" if op == 21 else "left"
    tests = [
        ("OnlyIf", f"require market.{key} == authority.key else 102", "", 10),
        ("Works", "require amount > 0", "require amount > 10", 10),
        ("OnlyThisPotPays", f"market.{field} = {rhs}", f"market.{field} = amount", 10),
        ("frame", "invoke(spl,", "market.magic = 0\ninvoke(spl,", 10),
        ("PaysOut", "u64(amount)", "u64(1)", 10),
        ("PaysOut", "explicit_bump(dex.vault_bump)", "explicit_bump(dex.decimals)", 10),
        ("PaysOut", "u8(dex.decimals)", "u8(dex.vault_bump)", 10),
        ("event", "log64(tag, amount,", "log64(tag, 0,", 10)]
    if op == 21:
        tests += [("Works", "if asked == 0", "if asked == 1", 0),
                  ("PaysOut", "u64(amount)", "u64(asked)", 0)]
    if op == 9:
        tests.append(("OnlyIf", "market.status == 2", "market.status == 0", 11))
    if op == 25:
        tests.append(("OnlyIf", " + 9999)", " + 0)", 10))
    for label,old,new,asked in tests:
        require(source.count(old) == 1, old)
        q = Payout(source.replace(old,new))
        domain, allowed, effects, _, _ = specification(q, op,
            full_buffer_if_uncleared=full_buffer_if_uncleared)
        if label == "OnlyIf":
            mismatch = z.And(q.ok, z.Not(allowed))
        elif label == "Works":
            mismatch = z.And(allowed, z.Not(q.ok))
        else:
            mismatch = z.And(allowed, q.ok, z.Not(effects[label]))
        witness(f"PotPayout {op} MUTATION REJECTED {label} {old}",
                domain, concrete(q,op,asked,short=old==" + 9999)"), mismatch)


def verify(source, op, *, full_buffer_if_uncleared=False):
    p = Payout(source)
    domain, allowed, effects, inputs, amount = specification(p,op,
        full_buffer_if_uncleared=full_buffer_if_uncleared)
    prefix = f"PotPayout {op} "
    # Discharge the premises of the product relaxation independently of
    # source acceptance and before using the bounds on the result.
    if op == 9:
        (prior,rate),(final,rate2) = inputs
        prove(prefix + "ordered insured bases", z.And(*p.domain),
              z.And(0 <= final, final <= prior, prior <= MAX, rate == rate2, fits(rate,8)))
    elif op == 25:
        (side,mark),(worth,rate) = inputs
        first = p.products[0][0]
        prove(prefix + "valid valuation bases", z.And(*p.domain,0 <= first,first <= MAX**2),
              z.And(fits(side,8), fits(mark,8), fits(rate,8), 0 <= worth))
    for i, ((_,a,b,reached),(x,y)) in enumerate(zip(p.products,inputs,strict=True)):
        prove(prefix + f"product {i} operands", z.And(domain,reached),
              z.And(a == x, b == y, fits(x,8), fits(y,8)))
    prove(prefix + "OnlyIf including dispatch", z.And(domain,p.ok), allowed)
    prove(prefix + "Works given VaultReady", z.And(domain,allowed), p.ok)
    for label,claim in effects.items():
        prove(prefix + label, z.And(domain,p.ok), claim)
    vault,dest = z.Ints("vault_balance destination_balance")
    qty = p.payload[1]
    funded = z.And(fits(vault,8), fits(dest,8), qty <= vault, dest + qty <= MAX)
    debit = ("market",POTS[op][1],8)
    out, received = vault - qty, dest + qty
    prove(prefix + "funded SPL movement", z.And(domain,p.ok,funded),
          z.And(fits(out,8), fits(received,8), vault - out == amount,
                received - dest == p.before[debit] - p.after[debit], out + received == vault + dest))
    unsigned = z.substitute(p.ok,(p.signed,z.BoolVal(False)))
    for asked in ((10,0) if op == 21 else (10,)):
        witness(prefix + "WITNESS signed success and unsigned refusal",
                domain, allowed, p.ok, z.Not(unsigned), funded, concrete(p,op,asked))
    controls(source,op,full_buffer_if_uncleared=full_buffer_if_uncleared)


if __name__ == "__main__":
    compiler = Path(os.environ.get("ROOTBIT_HOME", HERE.parents[1] / "rootbit")).resolve()
    sys.path.insert(0,str(compiler))
    import rb
    require(compiler in Path(rb.__file__).resolve().parents, "unexpected compiler")
    project = Path(sys.argv[1]).resolve()
    rows = json.loads((project / "inventory.json").read_text())["selectors"]
    products()
    for op in POTS:
        row = rows[str(op)]
        path = (project / row["output"]).resolve()
        require(row["generated"] and path.parent == project, "missing generated payout")
        raw = path.read_bytes()
        require(sha256(raw).hexdigest() == row["source_sha256"], "source digest mismatch")
        print("PotPayout", op, path.name, row["source_sha256"], flush=True)
        verify(raw.decode("utf8"), op)
