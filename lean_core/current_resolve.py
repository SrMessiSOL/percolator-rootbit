"""Core 16 at the source level, following Audit.Resolve.ResolveCall.

Check OnlyIf, Works, Effect and the unsigned example on a decoded call.
Compare Rootbit admission in both directions, including the raw ABI fields,
wind-down conditions and checked room for terminal transfers.
Assume the declared ABI loader, a successful slot read, checked primitives,
transaction isolation and enough compute. The proof excludes the ABI decoder,
error ordering, bytecode semantics, rollback, reachable histories and the
claims of Op 17.
"""
import ast
from hashlib import sha256
import json
from pathlib import Path
import re

import z3 as z

from current_core import CURRENT_COMPILER, UPSTREAM
from source_market import CheckedSource, ID, fits, prove, require

M = "market"
MARKER = int.from_bytes(b"MKTP", "little")


class Resolve(CheckedSource):
    """Reuse the byte-offset record and checked arithmetic model of source_market.

    Local variables can change under nested conditions. Store only into
    declared data fields of the single market. No metadata writes or CPI.
    """

    def __init__(self, source):
        from rb import ir
        require(ir.encode_typed(source)[0], "untyped resolution")
        lines = [s.strip() for s in source.splitlines() if s.strip()]
        require(lines[:3] == ["program resolve_market", "checked integers", "input tag:u8"],
                "unexpected resolution input")
        self.env, self.ix, self.refs, self.regions = {}, {}, {}, {}
        self.before, self.domain, self.constraints = {}, [], []
        self.meta = {M: {"lamports": self.symbol("market_rent", 8)}}
        self.clock = self.symbol("clock", 8)
        self.path = z.BoolVal(True)
        self.count = self.symbol("accounts", 8)
        self.ix_len = self.symbol("instruction_bytes", 8)
        self.length = self.symbol("market_bytes", 8)
        self.writable, self.owned = z.Bools("writable owned")
        ix_size = self.record("", lines[2].split()[1:])
        decl, role, mut, owned, *fields = lines[3].split()
        require((decl, role, mut, owned) == ("account", M, "mut", "owned"), "resolution account ABI")
        size = self.record(role, fields)
        self.guard(z.And(self.count == 1, self.ix_len == ix_size, self.length == size,
                         self.writable, self.owned))
        self.after = self.before.copy()
        stack, mutable = [], set()
        for line in lines[4:-2]:
            if line.startswith("if "):
                cond = self.expr(line[3:])
                require(z.is_bool(cond), line)
                stack.append((self.path, cond, set(self.env), False))
                self.path = z.And(self.path, cond)
            elif line in ("else", "end"):
                require(stack, "unmatched resolution branch")
                self.path, cond, scope, seen_else = stack.pop()
                for key in self.env.keys() - scope:
                    mutable.discard(key)
                    del self.env[key]
                if line == "else":
                    require(not seen_else, "duplicate else")
                    stack.append((self.path, cond, scope, True))
                    self.path = z.And(self.path, z.Not(cond))
            elif m := re.fullmatch(r"require (.+) else \d+", line):
                self.guard(self.expr(m[1]))
            elif m := re.fullmatch(fr"(let|var) ({ID}):u64 = (.+)", line):
                require(m[2] not in self.env, "shadowed local")
                value = self.expr(m[3])
                self.guard(fits(value, 8))
                self.env[m[2]] = value
                if m[1] == "var":
                    mutable.add(m[2])
            elif m := re.fullmatch(fr"({ID}(?:\.{ID})?) = (.+)", line):
                key, value = m[1], self.expr(m[2])
                if key in self.refs:
                    loc = self.refs[key]
                    self.guard(fits(value, loc[2]))
                    self.after[loc] = z.If(self.path, value, self.after[loc])
                else:
                    require(key in mutable, "invalid assignment to "+key)
                    self.guard(fits(value, 8))
                    self.env[key] = z.If(self.path, value, self.env[key])
            else:
                raise ValueError("unsupported resolution statement "+line)
        require(not stack and lines[-2:] == ["log64(16, now, gains, 0, 0)", "accept"],
                "unexpected end of resolution")
        for key in ("now", "gains"):
            self.guard(fits(self.env[key], 8))
        self.ok = z.And(*self.constraints)

    def read(self, node):
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == "is_zero"):
            require(not node.keywords and len(node.args) == 3, "invalid zero probe")
            role, start, size = node.args
            require(isinstance(role, ast.Name) and role.id == M and isinstance(start, ast.Constant)
                    and isinstance(size, ast.Constant) and size.value == 32
                    and (M, start.value, 32) in self.regions.values(), "expected a full authority key")
            return z.If(z.And(*(self.after[M, start.value+n, 8] == 0 for n in range(0, 32, 8))), 1, 0)
        return super().read(node)


def promises(p):
    """Audit.Resolve.Room and settled(resolved m), in the physical Market layout."""
    def word(at):
        return p.before[M, at, 8]

    def present(at):
        return z.Sum([word(at+n) for n in (0, 8, 16, 24)]) != 0

    pool, cross, gains, buffer, rewards = map(word, (360, 368, 376, 392, 400))
    done = gains == 0
    has_cross = present(112)
    loose = z.If(present(144), 0, buffer)
    to_cross = z.If(present(80), 0, loose)
    cross_after = z.If(has_cross, cross + pool + to_cross, 0)
    rewards_after = rewards + z.If(has_cross, loose - to_cross, pool + loose + cross)
    room = z.And(fits(cross_after, 8), fits(rewards_after, 8))
    allowed = z.And(p.count == 1, p.ix_len == 1, p.ix[0, 1] == 16, p.writable, p.owned,
                    p.length == 472, p.meta[M]["lamports"] != 0, p.before[M, 0, 4] == MARKER,
                    p.before[M, 4, 1] == 1, *(word(at) == 0 for at in (320, 328, 336, 344, 352)),
                    word(456) < p.clock, z.Implies(done, room))

    # The fixed ratio uses the pre-distribution pool. All other fields,
    # including gains and the narrow fields sharing the header, are retained.
    expected = dict(p.before)
    expected[M, 4, 1] = 2
    expected[M, 384, 8] = 0
    expected[M, 408, 8] = z.If(pool <= gains, pool, gains)
    expected[M, 416, 8] = gains
    for at, value in ((360, 0), (368, cross_after), (392, buffer-loose), (400, rewards_after)):
        expected[M, at, 8] = z.If(done, value, word(at))
    require(p.after.keys() == expected.keys(), "wrong output layout")
    return allowed, z.And(*(p.after[k] == expected[k] for k in expected))


def verify(project: Path):
    """Called by current_source after checking the linked image and compiler."""
    meta = json.loads((project/"build.json").read_bytes())
    inv = json.loads((project/"inventory.json").read_bytes())
    row = inv["selectors"]["16"]
    raw = (project/"resolve_market.root").read_bytes()
    digest = sha256(raw).hexdigest()
    require(meta["reference"] == UPSTREAM and meta["compiler"] == CURRENT_COMPILER
            and 16 in meta["generated"] and row["generated"] and not row["linked_only"]
            and row["operation"] == "IxOp.resolveMarket" and row["entry"] == "Resolve.resolveEntry"
            and row["output"] == "resolve_market.root"
            and row["source_sha256"] == digest == meta["bindings"]["16"]["source"],
            "unbound resolve_market.root")
    p = Resolve(raw.decode("ascii"))
    allowed, effect = promises(p)
    account_key = p.symbol("market_key", 32)
    domain = z.And(*p.domain)
    prove("ResolveCall.OnlyIf", z.And(domain, p.ok), allowed)
    prove("ResolveCall.Works", z.And(domain, allowed), p.ok)
    prove("ResolveCall.Effect", z.And(domain, p.ok), effect)

    # ResolveExamples.resolveCall: slot 77, seven lamports and one gain
    # still owed. No signer requirement occurs in the sole account declaration.
    winding = {(0, 4): MARKER, (4, 1): 1, (376, 8): 1}
    example = z.And(domain, p.clock == 77, p.meta[M]["lamports"] == 7,
                    p.count == 1, p.length == 472, p.ix_len == 1, p.ix[0, 1] == 16, p.writable, p.owned,
                    *(v == winding.get((at, width), 0) for (_, at, width), v in p.before.items()))
    prove("Resolve.Examples (16)", example, z.And(p.ok, p.after[M, 376, 8] != 0))
    from rootbit_observations import observations
    def present(at):
        return z.If(z.Or(*(p.before[M,at+n,8] != 0 for n in (0,8,16,24))),1,0)

    # Keep the independent ABI inputs, including malformed calls. In
    # particular, do not assume a valid marker or a successful loader.
    inputs = {"tag": p.ix[0,1], "role_count": p.count, "ix_bytes": p.ix_len,
              "market_bytes": p.length, "market_rent": p.meta[M]["lamports"],
              "is_writable": z.If(p.writable,1,0), "is_owned": z.If(p.owned,1,0),
              "marker": p.before[M,0,4], "slot": p.clock,
              "oi_long": p.before[M,320,8], "oi_short": p.before[M,328,8],
              "basis_long": p.before[M,336,8], "basis_short": p.before[M,344,8],
              "positions": p.before[M,352,8], "cross_key": present(112),
              "buffer_key": present(144), "reward_key": present(80)}
    fields = {"pool": (M,360,8), "cross": (M,368,8), "buffer": (M,392,8), "rewards": (M,400,8),
              "status": (M,4,1), "wind_down_slot": (M,456,8), "gains": (M,376,8),
              "lent": (M,384,8), "numerator": (M,408,8), "denominator": (M,416,8)}
    contract = observations(project, "resolve_ratio", 5,
        {**inputs, "balances.key": account_key,
         **{"balances."+k: p.before[loc] for k,loc in fields.items()}},
        {"balances."+k: p.after[loc] for k,loc in fields.items()}, None,
        z.And(domain,p.ok), "ResolveCall", admission=(domain,p.ok))
    return dict(selector=16, contract=contract, source_sha256=digest, scope=__doc__,
                source_obligations=["ResolveCall.OnlyIf", "ResolveCall.Works", "ResolveCall.Effect",
                                    "Resolve.Examples (16)"],
                assumptions=["declared ABI checks", "available clock", "checked primitive semantics",
                             "isolated execution with sufficient compute"],
                limitations=["source model only", "frame outside market data follows from restricted stores",
                             "no decoder, compiler, ELF, error order, rollback or history proof"],
                formal_equivalence=False)
