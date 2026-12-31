"""PayIn (521fd3c control or abe5eed project), symbolic execution of typed source.

Assume the fixed seven-role ABI, distinct accounts, a readable tag and u64
amount, the declared goal size, correct owned/writable checks, and adequate
compute. Model the signer's flag explicitly. Classic SPL is external. Its
TransferChecked success is assumed to move exactly its payload amount on
ordinary funded accounts, changing only source and vault. TokensReady and
local setup imply that success. We verify the call *before* assuming it
succeeds. This is not a proof of SPL, the ABI loader, IR, ELF, or runtime.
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
from source_market import CheckedSource, ID, MAX, WIDTH, fits, prove, require

SPL = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
TARGET = {6: 104, 8: 368, 24: 392}


class Credit(CheckedSource):
    """Share scalar and layout semantics, never the Port CLI's lowering."""
    def __init__(self, source):
        from rb import ir
        require(ir.encode_typed(source)[0], "missing typed IR")
        lines = [s for line in source.splitlines() if (s := line.split("#", 1)[0].strip())]
        require(re.fullmatch("program " + ID, lines[0]) and lines[1] == "checked integers"
                and lines[2] == "input tag:u8 amount:u64", "header")
        self.env, self.ix, self.refs, self.regions = {}, {}, {}, {}
        self.domain, self.constraints, self.roles = [], [], []
        self.meta, self.before, self.stores = {}, {}, []
        self.record("", lines[2].split()[1:])
        for line in lines[3:9]:
            decl, role, *fields = line.split()
            require(decl == "account" and role not in self.meta, line)
            flags = []
            while fields and ":" not in fields[0]:
                flags.append(fields.pop(0))
            self.meta[role] = {k: self.symbol(role+"."+k, w) for k, w in (("key",32), ("lamports",8))}
            self.roles.append((role, tuple(flags), self.record(role, fields)))
        self.domain.append(z.Distinct(*(v["key"] for v in self.meta.values())))
        require(lines[9] == f'callee spl "{SPL}"', "classic SPL only")
        self.signed = z.Bool("payer_signed")
        self.dex_len = self.symbol("dex_len", 8)
        # Disjoint record slices. Other DEX bytes are never accessible.
        self.dex = {(at, w): self.symbol(f"dex_{at}", w)
                    for at, w in [(0,4), (4,1), (5,1), (6,1), (7,1), (8,32), (40,32), (72,8)]}
        self.after = self.before.copy()
        self.path = z.BoolVal(True)
        self.guard(self.signed)
        branch = None
        for line in lines[10:-3]:
            if line.startswith("if "):
                require(branch is None, "nested branch")
                self.path = self.expr(line[3:])
                require(z.is_bool(self.path), line)
                branch = "then"
            elif line == "else":
                require(branch == "then", line)
                self.path = z.Not(self.path)
                branch = "else"
            elif line == "end":
                require(branch, line)
                branch, self.path = None, z.BoolVal(True)
            elif m := re.fullmatch(r"require (.+) else (\d+)", line):
                self.guard(self.expr(m[1]))
            elif m := re.fullmatch(fr"let ({ID}):(u\d+) = (.+)", line):
                require(branch is None and m[1] not in self.env, line)
                val = self.expr(m[3])
                self.guard(fits(val, WIDTH[m[2]]))
                self.env[m[1]] = val
            elif m := re.fullmatch(fr"(goal\.{ID}) = (.+)", line):
                loc = self.refs[m[1]]
                val = self.expr(m[2])
                self.guard(fits(val, loc[2]))
                self.stores.append((self.path, loc))
                self.after[loc] = z.If(self.path, val, self.after[loc])
            else:
                raise ValueError("unsupported credit statement: " + line)
        require(branch is None and lines[-1] == "accept", "exit")
        # Exactly one unconditional CPI, then one event.
        call = re.fullmatch(r"invoke\(spl,\[(.+)\],\[u8\((.+)\),u64\((.+)\),u8\((.+)\)\]\)", lines[-3])
        log = re.fullmatch(r"log64\((.+)\)", lines[-2])
        require(call and log, "expected one transfer and one log")
        self.metas = tuple(call[1].split(","))
        self.payload = tuple(self.expr(call[i]) for i in (2,3,4))
        self.event = tuple(self.expr(v.strip()) for v in log[1].split(","))
        for value, width in zip(self.payload+self.event, (1,8,1,8,8,8,8,8), strict=True):
            self.guard(fits(value, width))
        self.ok = z.And(*self.constraints)

    def read(self, node):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
            name, args = node.func.id, node.args
            if name in ("data_len", "load8", "load32", "key_matches"):
                require(isinstance(args[0], ast.Name) and args[0].id == "dex", name)
                if name == "data_len":
                    require(len(args) == 1, name)
                    return self.dex_len
                require(isinstance(args[1], ast.Constant) and type(args[1].value) is int, name)
                at = args[1].value
                width = {"load8": 1, "load32": 4, "key_matches": 32}[name]
                self.guard(at + width <= self.dex_len)
                val = self.dex[at, width]
                if name == "key_matches":
                    require(len(args) == 3 and isinstance(args[2], ast.Name), name)
                    return z.If(val == self.meta[args[2].id]["key"], 1, 0)
                require(len(args) == 2, name)
                return val
            require(name in ("u8", "u64"), name)
        return super().read(node)


def promises(p, op, *, current=False):
    """Audit/PayIn.Allowed, Goal.Got and Payment.PaysIn by ABI position."""
    portfolio = op == 6
    require(p.roles == [
        ("dex", ("owned",), 0), ("goal", ("mut","owned"), 904 if portfolio else 472),
        ("payer", ("signer",), 0), ("source", ("mut",), 0), ("mint", (), 0),
        ("vault", ("mut",), 0)], "unexpected account order, flags or sizes")
    tag, amount = p.ix[0,1], p.ix[1,8]
    target = ("goal", TARGET[op], 8)
    old = p.before[target]
    take = True if portfolio else z.Or(p.before["goal",4,1] == 0, p.before["goal",4,1] == 1)
    allowed = z.And(tag == op, p.signed,
        *(p.meta[r]["lamports"] > 0 for r in ("dex","goal","source","vault")),
        p.dex_len == 80, p.dex[0,4] == int.from_bytes(b"PDEX","little"),
        p.before["goal",0,4] == int.from_bytes(b"PFLO" if portfolio else b"MKTP","little"),
        p.before["goal",8 if portfolio else 16,32] == p.meta["dex"]["key"], take,
        p.dex[8,32] == p.meta["mint"]["key"], p.dex[40,32] == p.meta["vault"]["key"],
        0 < amount, old + amount < 2**64)
    # The record partitions every goal byte, including every position.
    # Count executed stores as well, so even redundant writes fail.
    writes = {target}
    reset = ("goal",4,4)
    if current and portfolio:
        require(p.refs["goal.bankrupt"] == reset, "incorrect u32 flag location")
        writes.add(reset)
    frame = z.And(*(z.Sum([z.If(path,1,0) for path,loc in p.stores if loc==key]) == 1
                    for key in writes),
                  *(z.Not(path) for path, loc in p.stores if loc not in writes),
                  *(val == p.before[loc] for loc, val in p.after.items() if loc not in writes))
    effect = z.And(p.after[target] == old + amount, fits(p.after[target], 8))
    code, qty, decimals = p.payload
    pays = z.And(p.metas == ("write(source)","read(mint)","write(vault)","sign(payer)"),
                 code == 12, qty == amount, decimals == p.dex[5,1])
    event = z.And(*(a == b for a, b in zip(p.event, (op,amount,0,0,0), strict=True)))
    claims = {"GoalGetsIt": effect, "frame": frame, "PaysIn": pays, "event": event}
    if current and portfolio:
        claims["clears entire bankruptcy flag"] = p.after[reset] == 0
    return allowed, claims


def witness(formula, label):
    solver = z.SolverFor("QF_LIA")
    solver.set(timeout=10000)
    solver.add(formula)
    require(solver.check() == z.sat, "missing concrete witness " + label)
    print(label, "amount", solver.model().eval(z.Int("ix_1")))


def verify(source, ops, *, current=False):
    p = Credit(source)
    tag, amount = p.ix[0,1], p.ix[1,8]
    prove("PayIn rejects other tags", z.And(*p.domain),
          z.Implies(p.ok, z.Or(*(tag == op for op in ops))))
    for op in ops:
        prefix = f"PayIn {op} "
        domain = z.And(*p.domain, tag == op)
        allowed, effects = promises(p, op, current=current)
        prove(prefix + "OnlyIf", z.And(domain, p.ok), allowed)
        prove(prefix + "Works given SPL success", z.And(domain, allowed), p.ok)
        for label, claim in effects.items():
            prove(prefix + label, z.And(domain, p.ok), claim)

        # Ordinary funded classic SPL success, with deltas derived from the
        # observed CPI payload, independently compared to the goal credit.
        src, vault = z.Ints("src_balance vault_balance")
        qty = p.payload[1]
        funded = z.And(fits(src,8), fits(vault,8), src >= qty, vault + qty <= MAX)
        out, received = src - qty, vault + qty
        delta = p.after["goal", TARGET[op], 8] - p.before["goal", TARGET[op], 8]
        prove(prefix + "funded SPL movement", z.And(domain, p.ok, funded),
              z.And(fits(out,8), fits(received,8), src - out == amount,
                    received - vault == delta, out + received == src + vault))
        unsigned = z.substitute(p.ok, (p.signed, z.BoolVal(False)))
        witness(z.And(domain, allowed, funded, p.ok, z.Not(unsigned), amount == 1,
                      p.before["goal", TARGET[op], 8] == MAX - 1),
                prefix + "WITNESS signed success and unsigned refusal at exact capacity")

        if current and op == 6:
            flag = ("goal",4,4)
            witness(z.And(domain,allowed,funded,p.ok,p.before[flag]==2**32-1,p.after[flag]==0),
                    prefix + "WITNESS old header with every bit set")
            reset = "goal.bankrupt = 0\n"
            require(source.count(reset)==1, "expected one reset")
            for replacement in ("", "goal.bankrupt = 1\n", reset+reset):
                q = Credit(source.replace(reset,replacement))
                ok, claims = promises(q, op, current=True)
                witness(z.And(*q.domain,ok,q.ok,q.before[flag]==1,
                              z.Not(z.And(claims["frame"],claims["clears entire bankruptcy flag"]))),
                        prefix+"MUTATION REJECTED header "+repr(replacement))

        field = {6:"capital", 8:"insurance", 24:"buffer"}[op]
        for label, old, new in (
            ("OnlyIf", "amount > 0", "amount >= 0"),
            ("Works", "amount > 0", "amount > 1"),
            ("GoalGetsIt", f"goal.{field} + amount", f"goal.{field} + 1"),
            ("frame", "invoke(spl,", "goal.magic = 0\ninvoke(spl,"),
            ("PaysIn", "u64(amount)", "u64(1)"),
            ("PaysIn", "write(source),read(mint),write(vault)", "write(vault),read(mint),write(source)"),
            ("PaysIn", "load8(dex, 5)", "load8(dex, 6)"),
            ("event", "log64(tag, amount,", "log64(tag, 0,"),
        ):
            require(source.count(old) == 1, old)
            mutant = Credit(source.replace(old, new))
            permitted, claims = promises(mutant, op, current=current)
            if label == "OnlyIf":
                mismatch = z.And(mutant.ok, z.Not(permitted))
            elif label == "Works":
                mismatch = z.And(permitted, z.Not(mutant.ok))
            else:
                mismatch = z.And(permitted, mutant.ok, z.Not(claims[label]))
            witness(z.And(*mutant.domain, mutant.ix[0,1] == op, mismatch),
                    prefix + "MUTATION REJECTED " + label + " " + repr(new))


if __name__ == "__main__":
    compiler = Path(os.environ.get("ROOTBIT_HOME", HERE.parents[1] / "rootbit")).resolve()
    sys.path.insert(0, str(compiler))
    import rb
    require(compiler in Path(rb.__file__).resolve().parents, "unexpected compiler")
    require(len(sys.argv) in (1,2), "expected optional candidate project path")
    project = Path(sys.argv[1]).resolve() if len(sys.argv)==2 else None
    if project:
        from build_port import CURRENT_COMPILER, CANDIDATE
        build = json.loads((project/"build.json").read_text())
        rows = json.loads((project/"inventory.json").read_text())["selectors"]
        require(build["reference"]==CANDIDATE and build["compiler"]==CURRENT_COMPILER
                and build["complete"] and not build["manual"] and len(build["generated"])==24
                and sha256((project/"program.elf").read_bytes()).hexdigest()==build["elf_sha256"],
                "expected a complete candidate")
    for stem, ops in (("deposit_collateral", (6,)), ("deposit_pot", (8,24))):
        name = stem+".root"
        raw = ((project or HERE)/name).read_bytes()
        if project:
            for op in ops:
                row = rows[str(op)]
                require(row["generated"] and row["output"]==name and
                        sha256(raw).hexdigest()==row["source_sha256"]==build["bindings"][str(op)]["source"],
                        "wrong PayIn binding")
        print(stem, "source sha256", sha256(raw).hexdigest(), flush=True)
        verify(raw.decode("utf8"), ops, current=bool(project))
