"""Build nine v16 instructions from checked source and compare the same ELF in every lane."""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from toolchain import use_rootbit
use_rootbit()


def load_tests(artifacts):
    # Historical replay modules read the artifacts argument during import.
    # Build-only deliberately needs neither fixtures nor a local VM.
    global v, extended, ledger, limits, order, policy
    argv = sys.argv
    try:
        sys.argv = [argv[0]] if artifacts is None else [argv[0], str(artifacts)]
        import check_v16 as v
        import check_v16_extended as extended
        import check_v16_ledger as ledger
        import check_v16_limits as limits
        import check_v16_order as order
        import check_v16_policy as policy
    finally:
        sys.argv = argv


ROUTES = (
    (3, "deposit"), (4, "withdraw"), (9, "ledger_profiles"), (9, "ledger_topup"),
    (54, "ledger_sync"), (37, "policy_liquidation"), (38, "policy_resolve"),
    (49, "policy_maintenance"), (58, "policy_redirect"), (59, "policy_init"),
)

ERRORS = {
    "instruction": "InvalidInstructionData", "accounts": "NotEnoughAccountKeys",
    "custom.37": 15, "custom.38": 27, "custom.31": 1, "custom.32": 4,
    "custom.33": "InvalidAccountData", "custom.34": 14, "custom.35": 17,
    "custom.36": 18, "custom.30": 25, "custom.18": 11, "custom.17": 21,
    "custom.24": 9, "custom.25": 8, "custom.26": 16, "custom.27": 10,
    "custom.28": 12, "custom.29": 3, "custom.22": 21, "custom.23": 14,
    "size.portfolio": 5, "size.market": 5, "size.ledger": 5,
    "pda.custody": 12, "pda.custody.authority": 12, "pda.authority": "InvalidArgument",
    "owner.market": "IncorrectProgramId", "owner.portfolio": "IncorrectProgramId",
    "owner.user": 11, "owner.custody": 11, "size.user": 11, "size.custody": 11,
    "owner.ledger": "IncorrectProgramId", "signer.owner": 6, "signer.admin": 6,
    "callee": 13, **{"mut." + name: 7 for name in ("market", "portfolio", "user", "custody", "ledger")},
}


def rust_transfer_source(path):
    """Test-only reconstruction of the pinned engine's two transfer policies."""
    from rb.project import source

    # Build only from reviewed whole lines. Preserve all shared checks and
    # their order. Refuse a stale profile if an anchor changes or repeats.
    edits = {
        "require market.group == market.key else 26": ('include "rust_group.inc"',),
        "require portfolio.group == market.key else 26": (),
        "require portfolio.capital <= market.total": (),
    }
    if path.name == "withdraw_v16.root":
        loss = "require portfolio.capital >= loss else 21"
        debit = "market.total = market.total - amount"
        edits[loss] = ('include "rust_loss.inc"', loss)
        edits[debit] = ('include "rust_debit.inc"', debit)
    lines = source(path).splitlines()
    keys = [line.strip() for line in lines]
    if any(keys.count(anchor) != 1 for anchor in edits):
        raise ValueError(f"review transfer profile for {path.name}")
    result = []
    for line, key in zip(lines, keys, strict=True):
        if key in edits:
            indent = line[:len(line) - len(line.lstrip())]
            result.extend(indent + row for row in edits[key])
        else:
            result.append(line)
    return source(path, text="\n".join(result) + "\n")


def portfolio_source(path, *, growth):
    from rb.project import source
    if not growth:
        return source(path)
    text = path.read_text()
    anchor = "require data_len(portfolio) == 9419 else 41"
    if text.count(anchor) != 1:
        raise ValueError("review the portfolio size policy")
    return source(path, text=text.replace(anchor, "zero_tail(portfolio)"))


def build(*, rust_transfers=False, joined=False, dynamic_market=False, multislot=False, positions=False):
    from rb.dispatch import bundle
    routes, options = link_recipe(rust_transfers=rust_transfers, joined=joined,
                                  dynamic_market=dynamic_market, multislot=multislot,
                                  positions=positions)
    return bundle(routes, **options)


def link_recipe(*, rust_transfers=False, joined=False, dynamic_market=False, multislot=False, positions=False):
    from rb.project import source

    if positions and not multislot:
        raise ValueError("position management requires multi-slot trading")
    if multislot and not dynamic_market:
        raise ValueError("multi-slot trading requires the runtime market initializer")
    if dynamic_market and not joined:
        raise ValueError("dynamic market requires the joined dispatch")
    routes = []
    for tag, name in ROUTES:
        read = rust_transfer_source if rust_transfers and tag in (3, 4) else source
        routes.append((tag, read(HERE.parent / "src" / f"{name}_v16.root")))
    errors = dict(ERRORS)
    if joined:
        # Preserve the original one-slot program as a separately reproducible control.
        trade = "multislot_trade_v16.root" if multislot else "first_fill_v16.root"
        if positions:
            trade = "position_trade_v16.root"
        errors.update({"owner.mint": 10, "custom.39": 2, "custom.40": 24, "custom.41": 5,
                       "custom.42": 26, "signer.signer_a": 6, "signer.signer_b": 6,
                       "owner.a": "IncorrectProgramId", "owner.b": "IncorrectProgramId",
                       "mut.a": 7, "mut.b": 7})
        root = HERE.parent / "src"
        name = "init_market_dynamic_v16.root" if dynamic_market else "init_market_v16.root"
        routes.extend([(0, source(root / name)),
                       (1, portfolio_source(root / "init_portfolio_v16.root", growth=True)),
                       (6, source(root / trade))])
    return routes, dict(outline=True, errors=errors, decode_first=True, allow_extra_accounts=True)


def check_ledger(binary, directory):
    """Keep the frozen workload, including both account lists for selector 9."""
    rows = []
    for group, tag, case, state, amount in ledger.cases():
        ref = ledger.execute(v.original, tag, case, state, amount)
        now = ledger.execute(binary, tag, case, state, amount)
        assert ref[3] == now[3], "signed transaction changed"
        arity = len(v.Transaction.from_bytes(ref[3]).message.instructions[0].accounts)
        rows.append((group, tag, case, amount, ref[1], now[1], ref[0] == now[0],
                     ref[2] == now[2], ref[-1], now[-1], ref[:-1] == now[:-1], arity))
    reference = HERE.parent / "fixtures" / "ledger-frozen.csv"
    with reference.open(newline="") as f:
        old = list(csv.reader(f))[1:]
    assert len(old) == len(rows) == 751
    assert all(r[:5] + r[8:9] == [str(v) if v is not None else "" for v in result[:5] + result[8:9]]
               for r, result in zip(old, rows)), "frozen ledger reference workload changed"
    with (directory / "ledger.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("group tag case amount original candidate accounts cpi original_cu candidate_cu matched arity".split())
        w.writerows(rows)
    for tag, arity, count, accepted in ((9, 5, 282, 102), (9, 6, 337, 127), (54, 3, 132, 53)):
        group = [r for r in rows if r[1] == tag and r[11] == arity]
        assert len(group) == count and sum(r[4] is None for r in group) == accepted
        print("ledger", tag, arity, sum(r[10] for r in group), "/", count,
              "higher CU", sum(r[9] > r[8] for r in group))
    for row in [r for r in rows if not r[10]][:10]:
        print("DIFF", row)
    return all(r[10] for r in rows)


# Every static form appears in a single transaction. Each tuple gives the
# tag, argument, account count and optionally a malformed-envelope case.
FULL = ((37, 1, 2), (49, 1, 2), (58, 1, 2), (59, 1, 2), (38, 1, 2), (3, 17, 6),
        (9, 5, 5), (9, 6, 6), (54, 0, 3), (4, 7, 7))


def instruction(tag, value, arity, fault=""):
    metas = [v.Meta(v.owner, True, False), v.Meta(v.market, False, True)]
    if tag in policy.NAMES:
        msg = policy.encode(tag, (value, 41) if tag == 38 else (value,))
    elif tag == 54:
        metas.append(v.Meta(ledger.LEDGER, False, True))
        msg = bytes([54])
    else:
        assert tag in (3, 4, 9)
        msg = bytes([tag]) + v.number(value)
        if tag in (3, 4):
            metas.append(v.Meta(v.portfolio, False, True))
        metas.extend((v.Meta(v.user, False, True), v.Meta(v.vault, False, True)))
        if tag == 4:
            metas.append(v.Meta(v.authority, False, False))
        metas.append(v.Meta(v.spl, False, False))
        if tag == 9 and arity == 6:
            metas.append(v.Meta(ledger.LEDGER, False, True))
    assert len(metas) == arity
    if fault == "short":
        msg = msg[:-1]
    elif fault == "long":
        msg += b"\x00"
    elif fault == "missing":
        metas.pop()
    elif fault == "extra":
        metas.append(v.Meta(v.key(70), False, False))
    elif fault == "short_missing":
        metas.pop()
        msg = msg[:-1]
    else:
        assert fault == ""
    return v.Instruction(v.program, msg, metas)


def cross_scenarios():
    yield "all", FULL, None
    yield "reverse", FULL[::-1], None
    yield "policy_after", FULL[5:] + FULL[:5], None
    yield "sync_first", FULL[8:] + FULL[:8], None
    for ix in FULL:
        tag, value, arity = ix
        form = f"{tag}_{arity}"
        for fault in ("short", "long", "short_missing", "missing", "extra"):
            # Five plus one account is the six-account overload. Six minus one
            # is the five-account overload and therefore must succeed.
            if tag == 9 and arity == 5 and fault == "extra":
                continue
            accept = fault == "extra" or (tag == 9 and arity == 6 and fault == "missing")
            yield f"{form}_{fault}", FULL + ((tag, value, arity, fault),), None if accept else len(FULL)
    for tag, bad in ((3, 2**96), (4, 2**96), (37, 10001), (38, 0),
                     (49, 10001), (58, 10001), (59, 2**64)):
        arity = next(n for op, _, n in FULL if op == tag)
        yield f"late_{tag}", FULL + ((tag, bad, arity),), len(FULL)


def transact(binary, state, ops):
    vm = v.LiteSVM()
    vm.add_program(v.program, binary)
    vm.set_account(v.payer.pubkey(), v.Account(10**10, b"", v.system))
    empty = v.Account(10**7, b"", v.system)
    for k in (v.owner, v.key(70)):
        vm.set_account(k, empty)
    keys = [*v.keys, ledger.LEDGER]
    for k, account in zip(keys, state, strict=True):
        vm.set_account(k, account)
    ixs = [instruction(*op) for op in ops]
    tx = v.Transaction.new_signed_with_payer(ixs, v.payer.pubkey(), [v.payer, v.signer],
                                             vm.latest_blockhash())
    result = vm.send_transaction(tx)
    failed = isinstance(result, v.FailedTransactionMetadata)
    meta = result.meta() if failed else result
    after = [vm.get_account(k) for k in keys]
    assert vm.get_account(v.owner) == vm.get_account(v.key(70)) == empty
    assert vm.get_account(v.payer.pubkey()) == v.Account(10**10 - meta.fee(), b"", v.system)
    if failed:
        assert after == state, "partial state after failure"
    inner = tuple(tuple((i.instruction(), i.stack_height()) for i in group)
                  for group in meta.inner_instructions())
    return (bytes(tx), str(result.err()) if failed else "", after, inner, meta.fee(),
            meta.compute_units_consumed())


def check_success(state, after, ops, inner, wire):
    # Independently check the main economic deltas instead of relying only
    # on a match between the two programs.
    def field(accounts, index, start, size=16):
        return int.from_bytes(accounts[index].data[start:start + size], "little")

    moved = sum(n * (1 if tag == 3 else -1) for tag, n, *_ in ops if tag in (3, 4))
    insurance = sum(n for tag, n, *_ in ops if tag == 9)
    total = moved + insurance
    for i, offset, width, delta in (
        (0, 749, 16, total), (0, 765, 16, insurance), (0, 781, 16, moved),
        (1, 148, 16, moved), (2, 64, 8, -total), (3, 64, 8, total),
    ):
        assert field(after, i, offset, width) - field(state, i, offset, width) == delta
    for tag, value, *_ in ops:
        if tag in policy.NAMES:
            for offset, data in policy.fields(tag, (value, 41) if tag == 38 else (value,)):
                assert after[0].data[offset:offset + len(data)] == data
    assert after[-1].data[:8] == ledger.MAGIC
    assert len(inner) == len(ops)
    txkeys = v.Transaction.from_bytes(wire).message.account_keys
    for calls, (tag, value, *_) in zip(inner, ops):
        if tag in (3, 4, 9):
            assert len(calls) == 1
            ix, height = calls[0]
            assert height == 2 and txkeys[ix.program_id_index] == v.spl
            assert bytes(ix.data) == b"\x03" + v.number(value, 8)
            expected = [v.vault, v.user, v.authority] if tag == 4 else [v.user, v.vault, v.owner]
            assert [txkeys[k] for k in ix.accounts] == expected
        else:
            assert not calls


def check_mixed(binary, directory):
    rows = []
    for n in (1, 2, 5):
        state = [*dict(extended.history(n))["insured"], ledger.ledger(bytes(176) + b"keep?")]
        for name, ops, expected_failure in cross_scenarios():
            a = transact(v.original, state, ops)
            b = transact(binary, state, ops)
            assert a[0] == b[0] and len(a[0]) <= 1232
            if expected_failure is None:
                assert not a[1], (n, name, a[1])
                check_success(state, a[2], ops, a[3], a[0])
            else:
                assert "((" + str(expected_failure) + "," in a[1], (n, name, a[1])
            rows.append((n, name, len(ops), len(a[0]), a[1], b[1], a[2] == b[2],
                         a[3] == b[3], a[4] == b[4], a[-1], b[-1], a[:-1] == b[:-1]))
    assert len({r[:2] for r in rows}) == len(rows) == 180
    assert sum(not r[4] for r in rows) == 42
    with (directory / "mixed.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("capacity case count bytes original candidate accounts cpi fees original_cu candidate_cu matched".split())
        w.writerows(rows)
    print("mixed transactions", len(rows), "accepted", sum(not r[4] for r in rows),
          "matches", sum(r[-1] for r in rows))
    for row in [r for r in rows if not r[-1]][:10]:
        print("DIFF", row)
    return all(r[-1] for r in rows)

def check_ledger_contract(binary, directory):
    """Replay the same SPL and metadata contracts on both TopUpInsurance arities."""
    import check_v16_contract as contract

    rows = []
    for group, name, state, _ in contract.cases(dict(extended.history(2))):
        if not (group in ("token", "bounds", "shape", "header", "engine", "wrapper") or
                (group in ("owner", "length") and name.startswith(("user", "custody")))):
            continue
        for count, items in ((5, []), (6, [ledger.ledger()])):
            trial = [state[0], *state[2:], *items]
            for quantity in (0, 7):
                a, b = (ledger.execute(e, 9, "", trial, quantity) for e in (v.original, binary))
                assert a[3] == b[3]
                rows.append((group, name, count, quantity, a[1], b[1], a[0] == b[0],
                             a[2] == b[2], a[4] == b[4], a[5], b[5], a[:-1] == b[:-1]))
    assert len({r[:4] for r in rows}) == len(rows) and len(rows) >= 252
    with (directory / "ledger-contract.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("group case arity amount original candidate accounts cpi fees original_cu candidate_cu matched".split())
        w.writerows(rows)
    print("ledger contracts", sum(r[-1] for r in rows), "/", len(rows),
          "same acceptance", sum((r[4] is None) == (r[5] is None) for r in rows))
    for row in [r for r in rows if not r[-1]][:8]:
        print("DIFF", row)
    return all(r[-1] for r in rows)

def check_transfer(binary, directory):
    v.replay(binary, directory)
    for suite in (order, extended, limits):
        suite.main(binary, directory)
    return True


def check_policy(binary, directory):
    previous = policy.out
    try:
        policy.out = directory
        return all([policy.compare(binary, "integrated", lane)
                    for lane in ("policy", "layouts", "envelope", "combined")])
    finally:
        policy.out = previous


def check_contract(binary, directory):
    import check_v16_contract as contract

    states = dict(extended.history(2))
    core = list(contract.compare(binary, states))
    additional = list(contract.compare(binary, states, contract.aggregate_cases))
    rows = core + additional
    assert len(core) == 654 and len(additional) == 24
    assert len({r[:4] for r in rows}) == len(rows)
    print("transfer contracts core", sum(r[8] for r in core), "/", len(core),
          "aggregates", sum(r[8] for r in additional), "/", len(additional))
    with (directory / "contract.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("group case tag amount original candidate accounts cpi exact ref_cu rb_cu".split())
        w.writerows(rows)
    print("contract", sum(r[8] for r in rows), "/", len(rows),
          "same acceptance", sum((r[4] is None) == (r[5] is None) for r in rows))
    for row in rows:
        if not row[8]:
            print("DIFF", row)
    return all(r[8] for r in rows)


def edge_scenarios():
    from fee_oracle.edge_replay import CASES
    from fee_oracle.check_width import vectors
    from fee_oracle.replay import CONFIGS

    # Reuse the original configuration vectors. The first six native vectors
    # are already in check_v16_limits, so count only its two additional ones.
    for label, floor, margin, move, fee, cap, minimum, funding in CASES:
        yield label, floor, margin, move, fee, cap, minimum, funding, (None, 1_400_000)
    for i, (floor, margin, move, cap) in enumerate(CONFIGS[6:]):
        yield f"invalid-{i}", floor, margin, move, 1, cap, 0, 0, (None, 1_400_000)
    for i, (name, floor, margin, move, fee, cap, _) in enumerate(vectors()):
        yield f"width-{name}-{i}", floor, margin, move, fee, cap, 0, 0, (None,)


def edge_inputs(initial):
    from transfer_vm import mutate, number
    for label, floor, margin, move, fee, cap, minimum, funding, budgets in edge_scenarios():
        state = initial
        for offset, width, value in (
            (502, 16, floor), (518, 16, floor + 1), (550, 8, margin),
            (638, 8, move), (574, 8, fee), (582, 16, cap), (598, 16, minimum),
            (622, 8, funding),
        ):
            state = mutate(state, 0, offset, number(value, width))
        for tag in (3, 4):
            for budget in budgets:
                yield label, tag, budget, state


def check_edges(binary, directory):
    from collections import Counter
    from budget_compat import assess

    rows = []
    evidence = Counter()
    initial = dict(extended.history(2))["insured"]
    for label, tag, budget, state in edge_inputs(initial):
        a, b = (v.run(e, state, tag, 7, limit=budget) for e in (v.original, binary))
        verdict = assess(a, b, budget or 200000)
        if not verdict.strict:
            evidence[verdict.reference_meter, verdict.candidate_meter] += 1
        rows.append((label, tag, budget or 200000, a[1], b[1], a[0] == b[0],
                     a[2][0] == b[2][0], a[3], b[3], verdict.strict))
    assert len(rows) == len({r[:3] for r in rows}) == 110
    with (directory / "edges.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("case tag budget original candidate accounts cpi original_cu candidate_cu matched".split())
        w.writerows(rows)
    print("additional ordinary budget pairs", sum(r[-1] for r in rows), "/", len(rows))
    print("full-meter statuses for strict differences (reference, candidate)", dict(evidence))
    for row in rows:
        if not row[-1]:
            print("DIFF", row)
    return all(r[-1] for r in rows)


LANES = {"transfer": check_transfer, "ledger": check_ledger, "policy": check_policy,
         "mixed": check_mixed, "ledger_contract": check_ledger_contract, "contract": check_contract, "edges": check_edges}


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("--rust-transfers", action="store_true",
                        help="diagnostic only: use pinned Rust group and capital rules")
    parser.add_argument("--joined", action="store_true",
                        help="add three restricted routes with the experimental growth compiler")
    parser.add_argument("--dynamic-market", action="store_true",
                        help="use runtime-sized market initialization in the joined dispatch")
    parser.add_argument("--multislot", action="store_true",
                        help="open positions across distinct manual assets using runtime slots")
    parser.add_argument("--positions", action="store_true",
                        help="include matched increases, reductions, closes and reversals")
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--build-only", action="store_true")
    options.add_argument("--lane", choices=tuple(LANES), action="append",
                         help="run one or more named lanes, default all")
    args = parser.parse_args()
    if args.positions:
        args.multislot = True
    if args.multislot:
        args.joined = args.dynamic_market = True
    if args.dynamic_market and not args.joined:
        parser.error("--dynamic-market requires --joined")
    binary = build(rust_transfers=args.rust_transfers, joined=args.joined,
                   dynamic_market=args.dynamic_market, multislot=args.multislot, positions=args.positions)
    print("transfer profile", "rust" if args.rust_transfers else "guarded", flush=True)
    digest = sha256(binary).hexdigest()
    directory = args.artifacts / ("integrated-" + digest[:12])
    directory.mkdir(parents=True, exist_ok=True)
    elf = directory / "percolator_rootbit.so"
    elf.write_bytes(binary)
    print("candidate", elf, len(binary), digest, flush=True)
    if args.build_only:
        return
    load_tests(args.artifacts)
    assert sha256(v.original).hexdigest() == policy.CONTROL
    print("reference", policy.CONTROL, flush=True)
    vm = v.LiteSVM()
    vm.add_program(v.program, binary)
    failed = []
    for lane in dict.fromkeys(args.lane or LANES):
        print("running", lane, flush=True)
        try:
            ok = LANES[lane](binary, directory)
        except SystemExit as exc:
            print("EXIT", lane, exc)
            ok = False
        print("result", lane, "pass" if ok else "fail", flush=True)
        if not ok:
            failed.append(lane)
    if failed:
        print("failed lanes", ", ".join(failed), flush=True)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
