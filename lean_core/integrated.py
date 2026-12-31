"""Build one Core ELF. Verify its linked writes, then replay signed Lean histories."""
import argparse
import csv
from collections import Counter
from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check
import init_dex
import matcher
import matcher_book_cases
import matcher_cases
import matcher_scale
import takeover_cases
import settlement_cases
from economic_path import economic_path
from scale.matrix import lean_close, lean_market, lean_trading

HERE = Path(__file__).resolve().parent
SELECTORS = {0, 2, *range(4, 18), 19, *range(21, 27)}
BASELINE_SHA = "19663c7c762316f0cd155dfe61cb8ad40e38783d2ebf15b99b6c3423daad46c5"
ELF_SHA = "9c14796772ab896597461f9385d99ab749ca55845950a0ddbb527a927ecfeae7"


def plan():
    routes, options, _ = check.plan()
    routes = [(t, s) for t, s in routes if t != 11 or s.startswith("program trade_empty\n")]
    group = (HERE / "trade_book.root").read_text(encoding="utf-8")
    options["errors"]["duplicate.trade_books"] = "InvalidArgument"
    routes.append((11, group))
    options.update(compact_math=True, compact_scan=True, compact_predicates=True, signed_word=True,
                   reuse_literals=True, word_proofs=True, owner_before_size=True,
                   packed_loads=True, prefix_loops=True, wide_ratio=True, tail_zero=True,
                   group_fallback=True, private_spills=True)
    options["trailing_inputs"] = {s for t, s in routes if t == 11 or s in options["trailing_inputs"]}
    portfolio = (HERE / "close_portfolio.root").read_text(encoding="utf-8")
    market = (HERE / "close_market.root").read_text(encoding="utf-8")
    routes.extend([(19, portfolio), (26, market)])
    options["header_guards"] = {portfolio: 2, market: 2}
    options["errors"].update({"alias.beneficiary.portfolio": 1, "mut.beneficiary": "InvalidAccountData",
                              "signer.beneficiary": "MissingRequiredSignature"})
    options["handler_errors"] = {market: {"mut.destination": "InvalidAccountData", "alias.destination.market": 1}}
    routes, options = init_dex.extend(routes, options)
    routes.extend(takeover_cases.TAKEOVER_ROUTES)
    options["trailing_inputs"].add(takeover_cases.SOURCE)
    for k, v in takeover_cases.TAKEOVER_ERRORS.items():
        assert options["errors"].setdefault(k, v) == v
    extra = matcher.routes()
    routes.extend(extra)
    options["trailing_inputs"].update(s for _, s in extra)
    for k, v in matcher.ERRORS.items():
        assert options["errors"].setdefault(k, v) == v
    options["dispatch_order"] = sorted({t for t, _ in routes})
    options["runtime_cpi_writes"] = {
        source: ("vault", ("source" if tag in (6, 8, 24) else "destination"))
        for tag, source in routes if tag in (6, 7, 8, 9, 21, 24, 25)
    }
    assert set(options["dispatch_order"]) == SELECTORS
    options["long_dispatch"] = True
    return routes, options


def inventory(handlers):
    """Count physical sites in the linked image, not runtime iterations."""
    totals = [sum(len(h[key] or ()) for h in handlers)
              for key in ("sites", "scalar_reads", "group_passes", "lookups")]
    assert totals == [99, 188, 10, 1], totals
    kinds = Counter(s["kind"] for h in handlers for s in h["sites"])
    assert kinds == {"word": 97, "region": 1, "clear": 1}, kinds
    fields = [f for h in handlers for f in h["direct_fields"] or ()]
    assert len(fields) == 191, len(fields)
    grouped = Counter(t for h in handlers for t in h["selectors"] for f in h["direct_fields"] or ()
                      if "group" in f)
    assert grouped == {10: 4, 11: 18, 12: 22, 15: 3, 23: 18}, grouped
    assert all((h["direct_fields"] is None) == (h["fixed_close"] is not None) for h in handlers)
    expected = {10: (1, 253, {"portfolio": 7}), 11: (2, 16, {"bid": 14, "ask": 14}),
                12: (2, 253, {"portfolio": 8}), 15: (2, 16, {"loser": 7, "taker": 12}),
                23: (3, 16, {"bid": 14, "ask": 14})}
    for handler in handlers:
        passes = handler["group_passes"]
        if not passes:
            continue
        tag, = handler["selectors"]
        count, capacity, writes = expected.pop(tag)
        assert len(passes) == count
        for i, group in enumerate(passes):
            assert tuple(group[k] for k in ("account", "capacity", "size", "stride", "validate")) == (
                "market", capacity, 472, 10808, i == 0)
        assert all(s["kind"] == "word" and s["header"] == 136 for s in handler["sites"])
        assert Counter(s["account"] for s in handler["sites"]) == writes
    assert not expected
    print("Checked 98 dynamic writes, 1 fixed region, 191 field assignments (65 grouped), "
          "188 scalar reads, 10 group passes and one lookup")


def build():
    routes, options = plan()
    image = check.bundle(routes, **options)
    report = check.check_bundle(routes, image, reads=True, fixed_regions=True, direct_fields=True, **options)
    tags = sorted(t for h in report["handlers"] for t in h["selectors"])
    assert tags == sorted(t for t, _ in routes)
    assert report["elf_sha256"] == sha256(image).hexdigest() == ELF_SHA, report["elf_sha256"]
    inventory(report["handlers"])
    for t, public, stop in ((19, False, 992), (26, True, 560)):
        handler, = (h for h in report["handlers"] if h["selectors"] == [t])
        proof = handler["fixed_close"]
        assert proof["zero_range"] == [40, stop]
        assert proof["public_refund"] == public and proof["recipient_signer"] != public
        assert proof["credit_range"] == [72, 80]
        assert proof["authority_offset"] == (264 if public else 128)
    print("Verified linked ELF", len(image), report["elf_sha256"], "selectors", sorted(set(tags)), flush=True)
    return image


def trading(images, wallets, program, balance, now):
    image, reference = images
    check.trade_limits(images, wallets, program, balance, now,
                       supported=("third market", "pending settlement", "side cut"))
    payer, dex, bid, owner, other, ctx = wallets
    seed, = (c for c in check.trade_cases(dex, ctx, bid, owner, other, program, balance, now)
             if c[0] == "trade open")
    fixture, = (c for c in check.paired_cases(seed, now) if c[0] == "paired open")
    _, (pair,), _, initial = fixture
    costs = []
    for q, cash, short, calls, failure in lean_trading.rounds(pair):
        state = lean_trading.collateral(initial, pair.keys[1:3], cash, short)
        label = f"paired lifecycle {q} {len(calls)} {short}"
        costs.append(check.replay(label, calls, failure, state, program, wallets, payer, bid, images))
    assert len(costs) == 48
    args = (*fixture, program, wallets, payer, bid, images)
    rows, large = lean_trading.boundary(args, image, reference, extended=True)
    assert len(rows) == 41 and len(large) == 2
    assert all(r["rootbit_invalid_argument_at"] == r["lean_invalid_argument_at"] for r in rows)
    print("48 paired histories and 41 account-count probes match. Oversize transactions excluded",
          [(v["markets"], v["prior"], v["wire_bytes"]) for v in large])


def summary(name, rows, expected, successes):
    accepted = [row for row in rows if row[1] is None]
    assert (len(rows), len(accepted)) == (expected, successes), (name, len(rows), len(accepted))
    assert all(min(r[2:]) > 0 for r in rows)
    print(f"{name} | {len(rows)} | {len(accepted)} | {len(rows)-len(accepted)} | "
          f"{sum(r[2] for r in accepted)} | {sum(r[3] for r in accepted)}", flush=True)


def compare_costs(groups, path):
    """Compare identical signed transactions, including late rejection costs."""
    print("\nSuite | Outcome | Wire | Cases | Rootbit CU | Lean CU | Prior CU | Lower | Equal | Higher")
    print("---|---|---|---:|---:|---:|---:|---:|---:|---:")
    for label, rows in groups:
        for failed in (False, True):
            for oversize in (False, True):
                cases = [r for r in rows if r[1] == failed and (r[2] > matcher_scale.WIRE) == oversize]
                if not cases:
                    continue
                assert not oversize or label == "Historical matcher"
                wire = "VM only" if oversize else "Fits"
                outcome = "Reject" if failed else "Success"
                current, lean = (sum(r[k] for r in cases) for k in (3, 4))
                counts = "- | - | - | -"
                if cases[0][5] is not None:
                    lower = sum(r[3] < r[5] for r in cases)
                    equal = sum(r[3] == r[5] for r in cases)
                    higher = [r for r in cases if r[3] > r[5]]
                    counts = f"{sum(r[5] for r in cases)} | {lower} | {equal} | {len(higher)}"
                    assert not higher, (label, "CU regression", higher)
                print(f"{label} | {outcome} | {wire} | {len(cases)} | {current} | {lean} | {counts}")
    if path:
        with path.open("x", newline="", encoding="utf-8") as dest:
            writer = csv.writer(dest)
            writer.writerow(("suite", "case", "rejected", "wire_bytes", "rootbit_cu", "lean_cu", "prior_cu"))
            for label, rows in groups:
                writer.writerows((label, *row) for row in rows)


def close_cases(image, reference, cases, tag, record):
    """Replay the original deterministic closure fixtures on the new pinned ABI.

    The shared matrix's aggregate comparator is deliberately locked to its
    historical SHA. Its one-case runner independently checks errors, state,
    fees, log events, CPI absence and return data for either executable.
    """
    if len(reference)!=255712 or sha256(reference).hexdigest()!=check.LEAN_SHA:
        raise ValueError("unexpected Lean Core image")
    rows=[]
    for case in cases:
        expected,lean_cu=lean_close.execute(reference,case,tag=tag,record=record)
        actual,rootbit_cu=lean_close.execute(image,case,tag=tag,record=record)
        assert actual==expected and min(lean_cu,rootbit_cu)>0,case.name
        signed,before,_,_,_,_=actual
        rows.append((case.name,case.error,rootbit_cu,lean_cu,sha256(signed).digest(),
                     tuple(sha256(bytes(a)).digest() if a else None for a in before)))
    assert len(rows)==len({r[0] for r in rows})==len({r[4:] for r in rows})
    return [row[:4] for row in rows]


def market_closures(image, reference):
    """Use the shared closure probes on the new 472-byte wire layout."""
    from dataclasses import replace
    cases = [replace(c, size=c.size + 16) for c in lean_market.cases()]
    def payload(case, dst):
        data = lean_market.market_data(case, dst)
        if "dirty" in case.flags:
            data[456:] = bytes([147]) * (case.size - 456)
        return data
    rows=close_cases(image,reference,cases,26,payload)
    assert len(rows)==50 and sum(r[1] is None for r in rows)==7
    return rows


def replay_extended(image,reference,baseline=None):
    dex = init_dex.measure(image, precedence=True)
    summary("InitDex", [(r["name"], r["error"], r["rootbit_cu"], r["lean_cu"]) for r in dex], 106, 10)
    summary("Takeover", takeover_cases.verify_takeover(image, reference), 126, 60)
    suites = (matcher_cases.check_matcher(reference, image, baseline=baseline),
              matcher_cases.check_matcher(reference, image, bulk=True, baseline=baseline),
              matcher_book_cases.check_book(reference, image, baseline=baseline),
              matcher_scale.compare(image, reference, baseline=baseline))
    for label, result, counts in zip(("Matcher", "Multi-market matcher", "Settlement with matcher",
                                      "Market and fill counts (v0)"), suites,
                                     ((71, 38, 33, 73), (39, 33, 6, 87), (57, 47, 10, 96),
                                      (760, 552, 208, 1424)), strict=True):
        assert tuple(result[k] for k in ("total", "success", "failed", "cpis")) == counts, result
        assert len(result["costs"]) == counts[0]
        print(f"{label} | {counts[0]} | {counts[1]} | {counts[2]} | "
              f"{result['rootbit_cu']} | {result['lean_cu']}", flush=True)
    rows=close_cases(image,reference,lean_close.cases(),19,lean_close.portfolio_data)
    assert len(rows)==45 and sum(r[1] is None for r in rows)==6
    summary("Closures",rows+market_closures(image,reference),95,13)
    return suites


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="new ELF file to create after all checks pass")
    parser.add_argument("--baseline", type=Path, help="compare to the pinned previous Core ELF")
    parser.add_argument("--costs", type=Path, help="write per-transaction matcher and economic costs")
    args = parser.parse_args()
    baseline = args.baseline.read_bytes() if args.baseline else None
    if baseline is not None and sha256(baseline).hexdigest() != BASELINE_SHA:
        raise ValueError("wrong Rootbit comparison image")
    reference = check.reference(HERE / "fixtures" / "core-521fd3c.elf")
    image = build()
    if baseline is not None:
        assert len(image) < len(baseline)
    print("\nWorkload | Cases | Accepted | Rejected | Accepted CU Rootbit | Accepted CU Lean")
    print("---|---:|---:|---:|---:|---:")
    suites=replay_extended(image,reference,baseline)
    summary("Settlement", settlement_cases.compare(image, reference), 57, 40)
    summary("Economic variants", settlement_cases.compare_variants(image, reference), 384, 227)
    out = StringIO()
    with redirect_stdout(out):
        check.run_sample([image, reference], strict=True, limits=trading)
    print("\n## Signed successful histories" + out.getvalue().split("## Signed successful histories")[-1])
    history = []
    receipts, covered = economic_path(image, reference, baseline=baseline, costs=history,
                                      budget_checks=True)
    assert covered == SELECTORS, sorted(SELECTORS - covered)
    print("All 23 selectors succeeded in one continuous history with 82 commits and 4 rollbacks.")
    print("Continuous history including failures, CU Rootbit and Lean",
          sum(r[1] for r in receipts), sum(r[2] for r in receipts))
    print("Counts include overlapping regression suites.")
    compare_costs([("Historical matcher", [r for suite in suites[:3] for r in suite["costs"]]),
                   ("Matcher v0", suites[3]["costs"]), ("Continuous Core", history)], args.costs)
    if args.output:
        with args.output.open("xb") as dest:
            dest.write(image)


if __name__ == "__main__":
    main()
