"""Independent checked-source model for CreateMarket on Lean Core 521fd3c.

Assume the exact ABI, distinct roles, valid owners and signer/writable flags,
an available clock and enough compute. Prove acceptance, complete writes
and event from the actual source. This does not model error precedence,
the lowering of source to IR, the linked ELF or the Solana runtime.
"""
import ast
from hashlib import sha256
from pathlib import Path
import re
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from backing_invariants import MAX, prove, require

ID = r"[a-zA-Z_]\w*"
WIDTH = {"u8": 1, "u16": 2, "u32": 4, "u64": 8, "pubkey": 32}


def fits(x, width):
    return z.And(0 <= x, x < 2**(width * 8))


class CheckedSource:
    """Recognize a small, deliberately closed source subset.

    Storage is keyed by (role, byte offset, byte width), independent of the
    spelling of field names. Conditional blocks may only guard or read.
    Fixed loops may only contain aligned word stores to opaque regions.
    """
    def symbol(self, name, width):
        x = z.Int(name)
        self.domain.append(fits(x, width))
        return x

    def record(self, role, declarations):
        at = 0
        for token in declarations:
            name, kind = token.split(":")
            ref = role + "." + name if role else name
            require(re.fullmatch(ID, name) and ref not in self.refs and ref not in self.regions and ref not in self.env, token)
            require(not role or name not in ("lamports", "key"), "reserved metadata name")
            opaque = re.fullmatch(r"opaque(\d+)", kind)
            width = int(opaque[1]) if opaque else WIDTH[kind]
            if not role:
                require(not opaque, token)
                self.ix[at, width] = self.env[name] = self.symbol("ix_" + str(at), width)
            else:
                if opaque:
                    require(width > 0, token)
                    self.regions[ref] = (role, at, width)
                else:
                    self.refs[ref] = (role, at, width)
                lane = 8 if opaque and width % 8 == 0 else width
                for pos in range(at, at + width, lane):
                    self.before[role, pos, lane] = self.symbol(f"{role}_{pos}", lane)
            at += width
        return at

    def __init__(self, source):
        lines = [s for line in source.splitlines() if (s := line.split("#", 1)[0].strip())]
        require(re.fullmatch("program " + ID, lines[0]) and lines[1] == "checked integers", "header")
        self.env, self.ix, self.refs, self.regions = {}, {}, {}, {}
        self.domain, self.constraints, self.roles = [], [], []
        self.meta, self.before, self.written = {}, {}, set()
        self.clock = self.symbol("clock", 8)
        require(lines[2].startswith("input "), "missing input")
        self.size = self.record("", lines[2].split()[1:])
        i = 3
        while lines[i].startswith("account "):
            _, role, *fields = lines[i].split()
            require(re.fullmatch(ID, role) and role not in self.meta, "role")
            flags = []
            while fields and ":" not in fields[0]:
                flags.append(fields.pop(0))
            self.meta[role] = {k: self.symbol(role+"."+k, w) for k, w in (("key", 32), ("lamports", 8))}
            self.roles.append((role, tuple(flags), self.record(role, fields)))
            i += 1
        self.after = self.before.copy()
        self.path = z.BoolVal(True)
        branch = None
        while i < len(lines) - 2:
            line = lines[i]
            if line.startswith("if "):
                require(branch is None, "nested condition")
                branch = self.env.copy()
                self.path = self.expr(line[3:])
                require(z.is_bool(self.path), "condition")
            elif line == "end":
                require(branch is not None, "unmatched end")
                self.env, branch, self.path = branch, None, z.BoolVal(True)
            elif m := re.fullmatch(r"require (.+) else (\d+)", line):
                self.guard(self.expr(m[1]))
            elif m := re.fullmatch(fr"let ({ID}):(u\d+) = (.+)", line):
                require(m[1] not in self.env, "shadowing")
                val = self.expr(m[3])
                self.guard(fits(val, WIDTH[m[2]]))
                self.env[m[1]] = val
            elif m := re.fullmatch(fr"({ID}\.{ID}) = (.+)", line):
                require(branch is None, "conditional write")
                self.store(self.refs[m[1]], self.expr(m[2]))
            elif m := re.fullmatch(fr"for ({ID}) in 0\.\.(\d+)", line):
                require(branch is None and m[1] not in self.env and 0 < int(m[2]) <= 256, "loop")
                body = re.fullmatch(fr"store64\(({ID}\.{ID}), (.+), (.+)\)", lines[i+1])
                require(body and lines[i+2] == "done", "expected one store64")
                role, start, length = self.regions[body[1]]
                for n in range(int(m[2])):
                    self.env[m[1]] = z.IntVal(n)
                    off = z.simplify(self.expr(body[2])).as_long()
                    require(off % 8 == 0 and 0 <= off <= length - 8, "out of range store")
                    self.store((role, start+off, 8), self.expr(body[3]))
                del self.env[m[1]]
                i += 2
            else:
                raise ValueError("unsupported source: " + line)
            i += 1
        log = re.fullmatch(r"log64\((.*)\)", lines[i])
        require(branch is None and log and i == len(lines)-2 and lines[-1] == "accept", "exit")
        self.event = [self.expr(v.strip()) for v in log[1].split(",")]
        require(len(self.event) == 5, "event")
        for value in self.event:
            self.guard(fits(value, 8))
        self.ok = z.And(*self.constraints)

    def guard(self, value):
        require(z.is_bool(value), "guard")
        self.constraints.append(z.Implies(self.path, value))

    def store(self, location, value):
        require(location in self.before and location not in self.written, location)
        require("mut" in next(f for r, f, _ in self.roles if r == location[0]), "immutable")
        self.guard(fits(value, location[2]))
        self.written.add(location)
        self.after[location] = value

    def expr(self, text):
        return self.read(ast.parse(text, mode="eval").body)

    def read(self, node):
        if isinstance(node, ast.Name):
            return self.env[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int and 0 <= node.value <= MAX:
            return z.IntVal(node.value)
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            role = node.value.id
            if node.attr in self.meta[role]:
                return self.meta[role][node.attr]
            return self.after[self.refs[role+"."+node.attr]]
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            a, b = self.read(node.left), self.read(node.comparators[0])
            return {ast.Lt: a < b, ast.LtE: a <= b, ast.Gt: a > b, ast.GtE: a >= b,
                    ast.Eq: a == b, ast.NotEq: a != b}[type(node.ops[0])]
        if isinstance(node, ast.BinOp):
            a, b = self.read(node.left), self.read(node.right)
            if isinstance(node.op, (ast.Div, ast.Mod)):
                require(z.is_int_value(b) and b.as_long() > 0, "nonconstant or zero divisor")
            value = {ast.Add: lambda: a+b, ast.Mult: lambda: a*b, ast.Div: lambda: a/b,
                     ast.Mod: lambda: a%b, ast.Sub: lambda: a-b}[type(node.op)]()
            self.guard(fits(value, 8))
            return value
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
            func, args = node.func.id, node.args
            if func == "clock_slot" and not args:
                return self.clock
            if func == "is_zero" and len(args) == 3:
                role, at, size = args
                require(isinstance(role, ast.Name) and isinstance(at, ast.Constant)
                        and isinstance(size, ast.Constant), "fixed span")
                return z.If(self.after[role.id, at.value, size.value] == 0, 1, 0)
            if func in WIDTH and func != "pubkey" and len(args) == 1:
                value = self.read(args[0])
                self.guard(fits(value, WIDTH[func]))
                return value
        raise ValueError(ast.dump(node))


def specification(program):
    """Lean CreateMarket.Allowed and marketOf, stated by wire offset."""
    p = program
    require(p.size == 217 and p.roles == [
        ("dex", ("mut", "owned"), 80), ("market", ("signer", "mut", "owned"), 472),
        ("mint", (), 0), ("oracle", (), 0)], "unexpected account layout")
    im, mm, liq, fee, move, oi, age, minimum, funding, front = (p.ix[1+8*i, 8] for i in range(10))
    reward, insurer, provider, refund = (p.ix[81+32*i, 32] for i in range(4))
    min_buffer = p.ix[209, 8]
    number = p.before["dex", 72, 8]
    square = z.IntVal(12) * move * move
    five = z.IntVal(5) * move + (square + 9999) / 10000
    fee_product = liq * five
    fund_cap = (funding / 2**32) % 65536
    # An exact integer inequality avoids rounding the fee product twice.
    allowed = z.And(p.ix[0, 1] == 2, p.meta["dex"]["lamports"] > 0,
                    p.before["dex", 0, 4] == int.from_bytes(b"PDEX", "little"),
                    p.before["dex", 8, 32] == p.meta["mint"]["key"], number > 0, number < MAX,
                    p.meta["market"]["lamports"] > 0, p.before["market", 0, 4] == 0,
                    im <= 10000, mm <= im, liq <= mm, 1 <= move, move <= 1500,
                    (mm - five - liq) * 10000 >= fee_product, im >= mm + move,
                    1 <= age, age <= 1512000, 1 <= minimum, minimum <= 10**17,
                    1 <= oi, oi <= 10**13, fee <= 1000, front <= 10000, min_buffer <= 10000,
                    z.Or(funding == 0, z.And(1 <= fund_cap, fund_cap <= 1000)),
                    z.Or(reward > 0, z.And(fee == 0, insurer > 0)), refund > 0)

    # All 472 market bytes are prescribed, including the two new words.
    market = {(0, 4): int.from_bytes(b"MKTP", "little"), (4, 1): 0, (5, 1): 0,
              (6, 2): front, (8, 8): number}
    keys = [p.meta["dex"]["key"], p.meta["oracle"]["key"], reward, insurer, provider, refund]
    market.update({(16+32*i, 32): key for i, key in enumerate(keys)})
    neutral = 2**62
    values = [im, mm, liq, fee, move, oi, minimum, age, funding, 0, p.clock, neutral, neutral, neutral,
              *([0] * 16), neutral, 0, min_buffer]
    market.update({(208+8*i, 8): value for i, value in enumerate(values)})
    expected = {("market", at, size): value for (at, size), value in market.items()}
    expected["dex", 72, 8] = number + 1
    require(set(expected) <= p.after.keys() and sum(w for _, w in market) == 472, "record offsets")
    state = z.And(*(actual == expected.get(location, p.before[location])
                    for location, actual in p.after.items()))
    frame = p.written == set(expected)
    event = z.And(*(actual == value for actual, value in
                    zip(p.event, (2, p.clock, number, 0, 0), strict=True)))
    return allowed, state, frame, event, square, fee_product


def product_bounds():
    # The unbounded square and fee product are the only nonlinear subterms.
    # Prove their bounds before relaxing them to independent integers.
    m, fee, step = z.Reals("m fee step")
    prove("CreateMarket product bounds",
          z.And(0 <= m, m <= 1500, 0 <= fee, fee <= 10000, 0 <= step, step <= 10200),
          z.And(0 <= 12*m*m, 12*m*m <= 27_000_000, 0 <= fee*step, fee*step <= 102_000_000),
          "QF_NRA")
    move, square = z.Ints("move square")
    five = 5 * move + (square + 9999) / 10000
    prove("CreateMarket five-step bound",
          z.And(0 <= move, move <= 1500, 0 <= square, square <= 27_000_000),
          z.And(0 <= five, five <= 10200))


def verify(source):
    p = CheckedSource(source)
    allowed, state, frame, event, square, product = specification(p)
    x, y = z.Ints("square_bound fee_bound")
    # The implication is important. Invalid ABI words must still be covered
    # when a malformed call fails the margin constraints.
    bounded = z.Implies(z.And(p.ix[33, 8] <= 1500, p.ix[17, 8] <= 10000),
                        z.And(0 <= x, x <= 27_000_000, 0 <= y, y <= 102_000_000))
    domain = z.And(*p.domain, bounded)
    require(frame, "extra or missing writes")
    for label, claim in (
        ("OnlyIf", z.Implies(p.ok, allowed)),
        ("Works", z.Implies(allowed, p.ok)),
        ("Effect and frame", z.Implies(p.ok, state)),
        ("Event", z.Implies(p.ok, event)),
    ):
        relaxed = z.substitute(claim, (product, y), (square, x))
        # Any nonlinear term missed by the relaxation must fail closed.
        pending = [relaxed]
        seen = set()
        while pending:
            term = pending.pop()
            if term.get_id() in seen:
                continue
            seen.add(term.get_id())
            if z.is_mul(term):
                require(sum(not z.is_int_value(v) for v in term.children()) <= 1, term)
            pending.extend(term.children())
        prove("CreateMarket source " + label, domain, relaxed)


def witness(source, label, change=None):
    # Use the exact products for satisfiability. Restrict the witnesses to
    # the five-move boundary: move 100, fee 40, MM 555. Both products are
    # then constants, including for a mutated program.
    if change is not None:
        old, new = change
        require(source.count(old) == 1, old)
        source = source.replace(old, new)
    p = CheckedSource(source)
    allowed, state, frame, event, _, _ = specification(p)
    observation = z.And(allowed, state, frame, event)
    goal = z.And(*p.domain, p.ok, observation if change is None else z.Not(observation))
    fixed = [(p.ix[offset, 8], z.IntVal(value)) for offset, value in ((33, 100), (17, 40), (9, 555))]
    test = z.SolverFor("QF_LIA")
    test.set(timeout=10000)
    test.add(z.simplify(z.substitute(goal, *fixed)))
    require(test.check() == z.sat, f"missing concrete witness: {label}")
    print("WITNESS" if change is None else "MUTATION REJECTED", label)


if __name__ == "__main__":
    raw = (HERE / "create_market.root").read_bytes()
    text = raw.decode("utf8")
    print("CreateMarket source sha256", sha256(raw).hexdigest(), flush=True)
    product_bounds()
    verify(text)
    witness(text, "accepted request at exact maintenance margin")
    witness(text, "excessive buffer rate", ("min_buffer <= 10000", "min_buffer <= 10001"))
    witness(text, "stale market word", ("for word in 0..16", "for word in 0..15"))
    witness(text, "wrong wind-down date", ("market.wind_down_slot = 0", "market.wind_down_slot = now"))
    witness(text, "wrong market number in event", ("log64(2, now, number,", "log64(2, now, number + 1,"))
