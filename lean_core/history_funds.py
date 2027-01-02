"""Money projections on one finite DEX ledger, conditional on the individual
reports' loaders, arithmetic, funded SPL operations, isolated callbacks, stable
identities, complete market visits, exact locks and fixed ABI effects. Assume
an atomic transaction and a complete initial ledger. External interventions
are restricted to gratuitous vault deposits. Reachability is not established.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import z3 as z

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"tools"), os.environ["ROOTBIT_HOME"]]
from backing_invariants import prove, require, words
from build_port import CANDIDATE, CURRENT_COMPILER
from certify_linked_bounty import CONTRACTS
from history_resolution import resolution_effect
from history_trades import trade_effect
from history_transfers import SELECTORS, transition
from history_walk_funds import walk_effect
from source_init import Creation
from source_market import CheckedSource
from source_price import Price


MARKET = (360, 368, 392, 400)
PORTFOLIO = (104, 112)
FRAME = (2, 4, 5, 14, 19, 22, 26, 27)
INPUTS = {
    "history-transfers.json": SELECTORS,
    "walk-funds.json": (10, 12),
    "history-trades.json": (11, 15, 23),
    "history-resolution.json": (13, 16, 17),
}


def check_frames(sources):
    # No recognized obligations at a fresh address. SPL initialization
    # follows the external contract checked separately in source_init.
    creation = Creation(sources[0])
    require(creation.account[64, 8] == 0, "new vault contains tokens")
    market = CheckedSource(sources[2])
    require(all(("market", at, 8) in market.written for at in MARKET), "market initialization")
    prove("2 new market cash words", z.And(*market.domain),
          z.And(*(market.after["market", at, 8] == 0 for at in MARKET)))

    from rb import ir
    from rb.language import Program
    source = sources[5]
    witness = (HERE/"new_portfolio.root").read_text().replace("reserved:u32", "bankrupt:u32")
    require(source == witness.replace("portfolio.reserved = 0", "portfolio.bankrupt = 0")
            and source.count("zero_tail(portfolio)") == 1, "portfolio witness")
    p = Program(ir.encode_typed(source)[0]).accounts["portfolio"]
    require(p.minimum == 72 and "prefix" in p.flags and
            all(p.minimum <= at and at + 8 <= 904 for at in PORTFOLIO), "prefix or length")
    require("require data_len(portfolio) == 904 else 32" in source, "portfolio length")

    # Parse all writes, including writes into opaque data.
    for op, model, role, lanes in ((4, Price(sources[4]), "market", MARKET),
                                   (14, CheckedSource(sources[14]), "market", MARKET),
                                   (22, CheckedSource(sources[22]), "portfolio", PORTFOLIO)):
        require(all(r == role and all(at + n <= pos or pos + 8 <= at for pos in lanes)
                    for r, at, n in model.written), f"{op} cash write")
        prove(f"{op} preserves every cash word", z.And(*model.domain),
              z.And(*(model.before[role, at, 8] == model.after[role, at, 8] for at in lanes)))

    # The same guards are checked on the supplied ELF in current-promises.
    # SOL rent is separate from quote-token money.
    for tag, contract in CONTRACTS.items():
        lanes = MARKET if tag == 26 else PORTFOLIO
        cells = {}
        def read(at, width):
            return cells.setdefault((at, width), z.Int(f"close_{tag}_{at}_{width}"))
        key = [z.Int(f"recipient_{i}") for i in range(4)]
        guards = contract.guards(read, key)
        cash = z.Sum([read(at, 8) for at in lanes])
        allowed = z.And(*(c for c, _ in guards),
                        *(z.And(x >= 0, x < 1 << (8*n)) for (_, n), x in cells.items()))
        prove(f"{tag} any eligible retirement erases zero quote money", allowed, cash == 0)


def induction(tags):
    v0, p0, v, p, v1, p1 = z.Ints("initial_v initial_p v p next_v next_p")
    i, o, a, d = z.Ints("received paid authorized donations")
    di, do, da, dd = z.Ints("incoming outgoing signed_loss gift")
    start = z.And(words(v0), 0 <= p0, p0 <= v0)

    def inv(V, P, I, O, A, D):
        return z.And(start, words(V), 0 <= P, P <= V, I >= 0, O >= 0, A >= O, D >= 0,
                     V == v0 + I - O + D, P == p0 + I - O, V - P == v0 - p0 + D)

    before = inv(v, p, i, o, a, d)
    after = inv(v1, p1, i + di, o + do, a + da, d + dd)
    prove("Initial DEX including a pre-funded surplus", start, inv(v0, p0, 0, 0, 0, 0))
    no_flow = z.And(di == 0, do == 0, da == 0, dd == 0)
    same = z.And(v1 == v, p1 == p)
    rules = {t:z.And(no_flow, same) for t in FRAME}
    for t in SELECTORS:
        direction = z.And(di > 0, do == 0, da == 0) if t in (6, 8, 24) else z.And(do > 0, di == 0)
        rules[t] = z.And(dd == 0, direction, transition(p, p1, v, v1, di, do, da))
    for group, formula in (((10, 12), walk_effect), ((11, 15, 23), trade_effect),
                           ((13, 16, 17), resolution_effect)):
        for t in group:
            rules[t] = z.And(no_flow, formula(v, p, v1, p1))
    require({0, *rules} == set(tags) and len(rules) == 23, "missing local projection")
    rules["rollback"] = z.And(no_flow, same)
    rules["external credit"] = z.And(di == 0, do == 0, da == 0, dd > 0, p1 == p, v1 == v + dd)
    for key, relation in rules.items():
        domain = z.And(before, words(v1), p1 >= 0, relation)
        prove(f"Mixed successor {key}", domain,
              z.And(after, p1 + v <= p + v1, v - v1 <= da))
    subset, other = z.Ints("subset other")
    prove("Any prefix and any subset of a complete ledger",
          z.And(before, subset >= 0, other >= 0, subset + other == p),
          z.And(subset <= v, o <= a, v0 + i + d <= v + a,
                z.Implies(a == 0, z.And(o == 0, v >= v0))))
    for label, mutant in (("unbacked internal credit", z.And(no_flow, p1 == p + 1, v1 == v)),
                          ("unsigned exit", z.And(v1 == v - 1, p1 == p - 1, do == 1,
                                                  di == 0, dd == 0, da == 0)),
                          ("partial rollback", z.And(no_flow, p1 == p, v1 == v - 1))):
        s = z.SolverFor("QF_LIA")
        s.add(before, words(v1), p1 >= 0, mutant, z.Not(after))
        require(s.check() == z.sat, label)
        print("MUTATION REJECTED", label)


def established(data, name):
    return (data.get("status") == "proved" and data.get("conserved") is True
            and (name != "history-transfers.json" or data.get("signed_outflow") is True))


def main(root):
    project = root/"project"
    meta = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    digest = sha256((project/"program.elf").read_bytes()).hexdigest()
    tags = meta["generated"]
    require(meta["complete"] and not meta["manual"] and len(tags) == 24
            and meta["compiler"] == CURRENT_COMPILER and meta["reference"] == CANDIDATE
            and digest == meta["elf_sha256"], "mixed history provenance")
    sources, hashes, reports = {}, {}, {}
    for tag in tags:
        key = str(tag)
        raw = (project/rows[key]["output"]).read_bytes()
        hashes[key] = sha256(raw).hexdigest()
        require(hashes[key] == rows[key]["source_sha256"] == meta["bindings"][key]["source"], key)
        sources[tag] = raw.decode()
    for name, group in INPUTS.items():
        raw = (root/name).read_bytes()
        data = json.loads(raw)
        require(established(data, name), "missing or failed accounting proof " + name)
        require(not established(dict(data, status="unknown"), name) and
                not established(dict(data, conserved=False), name), "accepted failed report")
        if name == "history-transfers.json":
            require(not established(dict(data, signed_outflow=False), name),
                    "accepted unproved withdrawal authority")
        require(data["reference"] == CANDIDATE and data["compiler"] == CURRENT_COMPILER
                and data.get("elf_sha256", data.get("build_elf_sha256")) == digest
                and data["formal_equivalence"] is False and sorted(data["selectors"]) == list(group)
                and data["source_sha256"] == {str(t): hashes[str(t)] for t in group}, name)
        reports[name] = sha256(raw).hexdigest()
    check_frames(sources)
    induction(tags)
    report = dict(compiler=CURRENT_COMPILER, reference=CANDIDATE, elf_sha256=digest,
                  source_sha256=hashes, reports=reports, selectors=tags, initialization=0,
                  fixed_effects_required=[2, 5, 14, 16, 19, 22, 26, 27], scope=__doc__,
                  status="proved", conserved=True, signed_outflow=True,
                  theorem="Conditional finite-prefix coverage, reserve and signed gross outflow",
                  formal_equivalence=False, release_ready=False)
    (root/"mixed-history.json").write_text(json.dumps(report, indent=2)+"\n")
    print("Mixed accounting induction checked for initialization and 23 successors on", digest)


if __name__ == "__main__":
    require(__debug__, "assertions required")
    main(Path(sys.argv[1]))
