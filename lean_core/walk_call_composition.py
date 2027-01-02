"""Compose Portfolio's on-source guards by forward substitution.

Each rule is obtained immediately after comparing actual rb.verify paths to
the interpreted source. A transition first checks that its input domain
follows from the types and the *proved* output ranges of earlier transitions.
Under that prefix we can rewrite its native guard to the source guard and use
the common successful post-state. A refusal kills the prefix on both sides.
No success indicator or per-stage post-state is supplied by the caller.

The two loops below instantiate that induction on a shared symbolic call.
Arithmetic cuts are per market and reused across both loops. Absent roles
are masked; the eight physical portfolio entries always participate in the
terminal reduction. This is a composition of source observations under the
premises of current_walk_call, not a compiler or runtime theorem.
"""
from collections import Counter
from hashlib import sha256

import z3 as z
from rb import ir
from rb.language import Program
from rb.verify import paths

from backing_invariants import MAX, prove, require, words


def variables(*roots):
    seen, names, todo = set(), {}, list(roots)
    while todo:
        term = todo.pop()
        if term.get_id() in seen:
            continue
        seen.add(term.get_id())
        if z.is_const(term) and term.decl().kind() == z.Z3_OP_UNINTERPRETED:
            require(z.is_int(term), "unexpected flag or opaque input")
            names[str(term)] = term
        else:
            todo.extend(term.children())
    return names


def compose_guards(source, native):
    # Each equality was proved on a domain established by its predecessors,
    # so use it only under the source prefix that establishes that domain.
    prefix = z.BoolVal(True)
    instances = []
    for left,right in zip(source, native, strict=True):
        instances.append(z.Implies(prefix, left == right))
        prefix = z.And(prefix, left)
    goal = z.Implies(z.And(*instances), z.And(*source) == z.And(*native))

    # This last inference needs propositional logic alone. Freeze individual
    # integer comparisons (never entire guards) consistently across the DAG.
    # This generalizes arithmetic, so unsatisfiability still implies validity
    # for the original, concretely substituted integer terms.
    todo, seen, atoms = [goal], set(), []
    while todo:
        node = todo.pop()
        if node.get_id() in seen:
            continue
        seen.add(node.get_id())
        if node.num_args() and z.is_int(node.arg(0)):
            require(z.is_bool(node), "non-predicate in admission")
            atoms.append((node, z.FreshBool("comparison")))
        else:
            todo.extend(node.children())
    skeleton = z.substitute(goal, *atoms)
    solver = z.Solver()
    solver.set(timeout=10000)
    solver.add(z.Not(skeleton))
    require(solver.check() == z.unsat, "whole walk admission differs")
    return len(atoms)


class Word:
    """A term and its established upper bound on a successful prefix."""
    def __init__(self, value, limit=MAX, scope=None):
        self.value, self.limit, self.scope = value, limit, scope
        # Local proxy used only to check entailment of a consumer's domain.
        # It is absent from the composed guards and results.
        self.proxy = z.FreshInt("range")
        self.bounds = [0 <= self.proxy, self.proxy <= limit]


def choose(test, yes, no):
    require(yes.scope == no.scope, "incompatible branch scopes")
    return Word(z.If(test, yes.value, no.value), max(yes.limit, no.limit), yes.scope)


def vector(name, values):
    return {str(k): v for k,v in zip(z.IntVector(name,8), values, strict=True)}


class Builder:
    def __init__(self, path):
        self.path, self.rules = path, {}

    def record(self, name, label, inputs, domain, source, post, result):
        # The cursor comparison already contains the fully unrolled scan.
        # The aggregate budget is an independent check, not an input.
        if name in {"lookup", "budget"}:
            return
        if name == "margin":
            name = "mm" if label.startswith("maintenance") else "im"
        raw = (self.path/result["file"]).read_bytes()
        require(result["admission_checked"] and result["verification"]["status"] == "proved"
                and sha256(raw).hexdigest() == result["sha256"], "unchecked rule "+name)
        # Specialize the arbitrary unused metadata in observations to zero.
        program = Program(ir.encode(raw.decode("utf8")))
        inputs = dict(inputs, **{"balances.owner": z.IntVal(0)})
        guards = []
        for state in paths(program):
            require(inputs.keys() == state.initial.keys(), name+" incomplete invocation")
            bindings = [(state.initial[k], value) for k,value in inputs.items()]
            guards.append(z.substitute(z.And(*state.conditions), *bindings))
        native = z.Or(*guards)
        prove(label+" instantiated guard", domain, native == source)

        guarantees = [words(*post.values())]
        if name == "entry":
            guarantees.append(z.Int("count") <= 8)
        elif name == "look":
            guarantees.append(post["kept"] <= z.Int("mm"))
        elif name == "trigger":
            a = post["attempt"]
            guarantees += [a <= 1, z.Implies(z.And(a == 1, z.Int("missing") == 0),
                                            z.Int("status") == 0)]
        elif name == "close":
            guarantees.append(post["closed"] <= z.Int("n")+1)
        elif name == "visit":
            guarantees.append(z.Or(*(post["offset"] == 96*i for i in range(8))))
        prove(label+" outgoing domain", z.And(domain, source), z.And(*guarantees))
        terms = variables(domain, source, native, *post.values())
        self.rules[name] = terms, domain, source, native, post

    def raw(self, key, limit=MAX):
        require("call_"+key not in self.inputs, "duplicate field "+key)
        value = z.Int("call_"+key)
        self.inputs[str(value)] = limit
        return Word(value, limit)

    def carry(self, new, old):
        # Only a postcondition proved on the current visit may override
        # an unconditional wire and escape to a later loop iteration.
        require(self.scope is not None and new.scope == self.scope and old.scope is None,
                "invalid conditional carry")
        return Word(z.If(self.present, new.value, old.value), max(new.limit, old.limit))

    def apply(self, name, **args):
        formals, domain, source, native, post = self.rules[name]
        require(args.keys() == formals.keys(),
                name+" wrong arguments "+str(set(args)^set(formals)))
        require(all(w.scope is None or w.scope == self.scope for w in args.values()),
                "unguarded conditional result")
        refs = [(var, args[key].proxy) for key,var in formals.items()]
        facts = z.And(*(fact for w in args.values() for fact in w.bounds))
        prove(str(self.tag)+" pass handoff "+name, facts, z.substitute(domain, *refs))

        # Apply exactly the proved substitution, including every prior
        # source result, to both guards. On a successful prefix their
        # invocation domains hold by the entailment above. Therefore the
        # occurrence below can be rewritten even on a refusing invocation.
        bindings = [(var, args[key].value) for key,var in formals.items()]
        def instantiate(expr):
            return z.substitute(expr, *bindings)
        left, right = instantiate(native), instantiate(source)
        required = z.Implies(self.present, left)
        self.native.append(required)
        self.source.append(z.Implies(self.present, right))
        self.calls[name] += 1

        out = {key: Word(instantiate(expr), scope=self.scope) for key,expr in post.items()}
        if name == "look":
            out["kept"].bounds.append(out["kept"].proxy <= args["mm"].proxy)
        elif name == "trigger":
            a = out["attempt"].proxy
            out["attempt"].bounds += [a <= 1, z.Implies(
                z.And(a == 1, args["missing"].proxy == 0), args["status"].proxy == 0)]
        elif name == "close":
            out["closed"] = Word(out["closed"].value, args["n"].limit + 1, self.scope)
        return out

    def on(self, phase=None, i=None):
        self.scope = (phase, i) if phase else None
        self.present = i < self.count.value if phase else z.BoolVal(True)

    def select(self, offset):
        result = self.rows[0].copy()
        for i, row in enumerate(self.rows[1:], 1):
            result = {k: choose(offset.value == i*96, row[k], v) for k,v in result.items()}
        # The result is used only inside this visit. The offset domain
        # proved for visit makes the default branch exactly slot zero.
        for v in result.values():
            v.scope = self.scope
        return result

    def store(self, offset, written):
        for i,row in enumerate(self.rows):
            for key, old in row.items():
                if key in written:
                    new = written[key]
                else:
                    # The survivor writes only offsets 56 through 88.
                    new = Word(z.If(written["cleared"].value == 1, 0, old.value),
                               old.limit, self.scope)
                update = Word(z.If(offset.value == 96*i, new.value, old.value),
                              max(new.limit, old.limit), self.scope)
                row[key] = self.carry(update, old)

    def market(self, i):
        def field(key, limit=MAX):
            return self.raw("market_"+str(i)+"_"+key, limit)
        m = {key: field(key) for key in (
            "rent sought pool cross lent owed long_k short_k long_oi short_oi long_raw "
            "short_raw last age mark minimum since buffer legs rise fall contracts "
            "value_high value_low mm_high mm_low im_high im_low ceiling_high "
            "ceiling_low threshold closed").split()}
        m.update(marker=field("marker",2**32-1), linked=field("linked",2**256-1),
                 target=field("target",2**256-1), status=field("status",255))
        return m

    def visit(self, m, previous, free, debt):
        def column(key):
            return [row[key] for row in self.rows]
        cursor = self.apply("visit", dex=self.dex, previous=previous,
            **{k:m[k] for k in ("rent","marker","linked","target","sought")},
            **vector("active",column("active")), **vector("id",column("id")),
            **vector("key",column("key")))
        self.previous = self.carry(cursor["previous"], previous)
        row = self.select(cursor["offset"])
        long = row["side"].value == 1
        def side(key):
            return choose(long, m["long_"+key], m["short_"+key])
        def other(key):
            return choose(long, m["short_"+key], m["long_"+key])
        index = Word(z.If(row["side"].value == 0, row["entry"].value, side("k").value),
                     scope=self.scope)
        book = self.apply("book", rise=m["rise"], fall=m["fall"], gain=row["unpaid"],
                          owed=m["owed"], locked=row["lock"])
        funds = self.apply("collect", pool=m["pool"], cross=m["cross"], lent=m["lent"],
                           used=book["used"])
        def margin(name):
            return self.apply(name, units=row["units"], basis=side("raw"), oi=side("oi"),
                contracts=m["contracts"], minimum=m["minimum"], value_high=m["value_high"],
                value_low=m["value_low"], share_high=m[name+"_high"],
                share_low=m[name+"_low"])["margin"]
        mm, im = margin("mm"), margin("im")
        payment = self.apply("pay", **funds, gain=book["gain"], owed=book["owed"],
            status=m["status"], ceiling_low=m["ceiling_low"], ceiling_high=m["ceiling_high"])
        look = self.apply("look", left=book["lock"], mm=mm, paid=payment["paid"],
                          due=book["due"], free=free, debt=debt)
        if self.scope[0] == 1:
            self.free = self.carry(look["free"], free)
            self.debt = self.carry(look["debt"], debt)
            return

        # On replay free and debt above are zero. The actual collection
        # below starts at the preceding second-pass market's free/spare.
        step = self.apply("step", free=self.free, spare=self.spare, due=book["due"],
            kept=look["kept"], mm=mm, pool=payment["pool"], cross=payment["cross"], lent=payment["lent"])
        gone = self.zero
        base = dict(units=row["units"], side=row["side"], lock=step["lock"], unpaid=payment["gain"])
        if self.tag == 12:
            inputs = dict(status=m["status"], mark=m["mark"], now=self.clock, last=m["last"],
                age=m["age"], threshold=m["threshold"], missing=step["missing"], side=row["side"],
                lock=step["lock"], unpaid=payment["gain"])
            trigger = self.apply("trigger", **inputs)
            close = self.apply("close", **inputs, attempt=trigger["attempt"], units=row["units"],
                since=m["since"], index=index, had=side("oi"), own=side("raw"),
                opposite=other("oi"), other=other("raw"), buffer=m["buffer"], legs=m["legs"],
                closed=m["closed"], mm=mm, im=im, cross=step["cross"], pool=step["pool"],
                lent=step["lent"], free=step["free"], n=self.spare)
            gone = Word(z.If(close["closed"].value > self.spare.value, 1, 0), 1, self.scope)
            self.spare = self.carry(close["closed"], self.spare)
        else:
            self.spare = self.carry(step["spare"], self.spare)
        self.free = self.carry(step["free"], self.free)
        written = self.apply("row", **base, gone=gone, index=index, mm=mm, im=im)
        self.store(cursor["offset"], written)

    def compose(self, tag):
        self.tag, self.calls, self.inputs = tag, Counter(), {}
        self.native, self.source = [], []
        self.on()
        self.zero = Word(z.IntVal(0), 0)
        self.clock = self.raw("clock")
        self.dex = self.raw("dex",2**256-1)
        self.count = self.raw("count",253)
        self.rows = []
        for i in range(8):
            def field(key, limit=MAX):
                return self.raw("slot_"+str(i)+"_"+key, limit)
            row = {k:field(k) for k in ("id","units","entry","unpaid","mm","im","lock")}
            row.update(active=field("active",255), side=field("side",255), key=field("key",2**256-1))
            self.rows.append(row)
        markets = [self.market(i) for i in range(8)]
        entry = self.apply("entry", wire=self.raw("tag",255), dex=self.dex,
            link=self.raw("link",2**256-1), dex_sol=self.raw("dex_sol"),
            magic=self.raw("magic",2**32-1), marker=self.raw("marker",2**32-1),
            rent=self.raw("rent"), length=self.raw("length"), count=self.count,
            capital=self.raw("capital"), **vector("occupied",[r["active"] for r in self.rows]))
        self.free, self.debt, self.previous = entry["free"], entry["debt"], entry["previous"]
        for i,m in enumerate(markets):
            self.on(1,i)
            self.visit(m, self.previous, self.free, self.debt)
        self.on()
        gate = self.apply("gate", free=self.free, total=self.debt)
        self.free, self.previous = gate["free"], gate["previous"]
        # In CloseBroken the source resets this counter to literal zero.
        self.spare = gate["spare"] if tag == 10 else self.zero
        for i,m in enumerate(markets):
            self.on(2,i)
            self.visit(m, self.previous, self.zero, self.zero)

        self.on()
        columns = {}
        for at,key in ((208,"mm"),(216,"im"),(224,"lock")):
            columns.update(vector("column_"+str(at),[row[key] for row in self.rows]))
        final = self.apply("totals", **columns, old_bankrupt=self.raw("flag",2**32-1),
                           spare=self.spare)
        expected = Counter({k:16 for k in ("visit","book","collect","mm","im","pay","look")})
        expected.update(entry=1, gate=1, step=8, row=8, totals=1)
        if tag == 12:
            expected.update(trigger=8, close=8)
        require(self.calls == expected, "incomplete call")
        # Congruence under a successful prefix; substitutions are local
        # to each conjunct since later domains need not hold on refusal.
        src, rb = z.And(*self.source), z.And(*self.native)
        comparisons = compose_guards(self.source, self.native)
        names = variables(src, rb, *(w.value for w in final.values()))
        require(names.keys() <= self.inputs.keys(), "unbound intermediate state")
        return dict(calls=dict(self.calls), guard_pairs=len(self.native), rows=8,
                    comparisons=comparisons, input_terms=len(names), final_fields=sorted(final),
                    conditional_admission_both_ways=True)
