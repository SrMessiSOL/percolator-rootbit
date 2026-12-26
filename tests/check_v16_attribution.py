"""C07/C08. Measure transfer work only after comparing complete receipts."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

from check_v16 import base, build, original, out, run, LiteSVM, FailedTransactionMetadata, spl
from check_v16_extended import history
from check_v16_integrated import ERRORS
from solders.compute_budget import ComputeBudget
from rb import dispatch
from rb.compiler import Compiler
from rb.project import source

ORIGINAL = "8c1d180ec7a0a37edb07069615e33e26659998452c0cbc0f4f4e9b22351bc961"
C13 = "86787d57c988e7e75e8e1237b9cadcbdf1937e2bb9a01ba84bdee190e0099085"
MAX = 1_400_000


def digest(elf):
    return sha256(elf).hexdigest()


def measure(elf, state, tag, amount, limit, budget=None):
    vm = LiteSVM()
    if budget is not None:
        budget.compute_unit_limit = limit or 200000
        vm = vm.with_compute_budget(budget)
    logs = []
    submit = vm.send_transaction

    def capture(tx):
        receipt = submit(tx)
        meta = receipt.meta() if isinstance(receipt, FailedTransactionMetadata) else receipt
        logs.extend(meta.logs())
        return receipt

    vm.send_transaction = capture
    result = run(elf, state, tag, amount, limit=limit, vm=vm)
    meter = [int(line.split()[2]) for line in logs if line.startswith("Program consumption: ")]
    invocation = [line.split() for line in logs if line.startswith(f"Program {spl} consumed ")]
    split = ("", "", "")
    if result[1] is None and amount:
        assert len(invocation) == 1
        inner, left = int(invocation[0][3]), int(invocation[0][5])
        consumed = result[3]
        split = ((limit or 200000) - left, inner, consumed - ((limit or 200000) - left) - inner)
        assert all(x >= 0 for x in split) and sum(split) == consumed
    return result, meter, split


def fixtures():
    # Ordinary default budgets. These are not the historical weighted
    # matrix. Every snapshot follows the upstream public instructions.
    for capacity in (1, 2, 5):
        for fee in (0, 30):
            for stage, state in history(capacity, trade_fee=fee):
                for tag in (3, 4):
                    for amount in (0, 7):
                        yield (capacity, fee, stage, tag, amount, None), state
    # Preserve the normal aborts. An explicit budget changes message bytes.
    for span in (0, 29, 109, 139, 189, 699):
        cfg = dict(floor=3749-span, move=9990, fee=1, cap=1) if span else None
        state = next(s for name, s in history(2, config=cfg) if name == "insured")
        for tag in (3, 4):
            for limit in ((None, MAX) if span else (MAX,)):
                yield (2, 0, f"span{span}" if span else "insured", tag, 7, limit), state


def emit(directory, name, columns, rows):
    path = directory / f"ATTRIBUTION_{name}.csv"
    with path.open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(columns.split())
        w.writerows(rows)
    print(name, len(rows), digest(path.read_bytes()), flush=True)


def rowsummary(label, rows):
    for tag in (3, 4):
        group = [row for row in rows if row[3] == tag and row[4] and not row[5] and row[7]]
        print(label, tag, len(group), sum(row[8] for row in group), sum(row[9] for row in group),
              sum(row[9] > row[8] for row in group))


def ordinary(variants, fixtures):
    rows = []
    for (capacity, fee, stage, tag, amount, limit), state in fixtures:
        ref = measure(original, state, tag, amount, limit)
        a = ref[0]
        outcomes = {key: measure(elf, state, tag, amount, limit) for key, elf in variants.items()}
        assert all(r[0][2][1:] == a[2][1:] for r in outcomes.values())
        root = outcomes["integrated"]
        b = root[0]
        equal = a[:3] == b[:3]
        ok = equal and a[1] is None
        if ok and amount:
            assert ref[2][1] == root[2][1]
        rows.append([capacity, fee, stage, tag, amount, limit, equal, ok, a[3], b[3],
                     a[1], b[1], *ref[2], *root[2],
                     *(v for k, r in outcomes.items() if k != "integrated"
                       for v in (r[0][3], r[0][:3] == a[:3]))])
    return rows


def sensitivities(variants, fixtures):
    metrics = ("mem_op_base_cost", "create_program_address_units", "sysvar_base_cost",
               "syscall_base_cost", "invoke_units")
    rows = []
    for attrs, state in fixtures:
        n, fee, stage, tag, amount, limit = attrs
        if n != 2 or fee or limit or stage != "insured":
            continue
        expected = run(original, state, tag, amount)
        for name, elf in variants.items():
            plain = run(elf, state, tag, amount)
            assert plain[:3] == expected[:3] and plain[1] is None
            assert plain == measure(elf, state, tag, amount, None, ComputeBudget(False))[0]
            row = [tag, amount, name, plain[3]]
            for metric in metrics:
                deltas = []
                for increment in (1, 2):
                    budget = ComputeBudget(False)
                    setattr(budget, metric, getattr(budget, metric) + increment)
                    observed = measure(elf, state, tag, amount, None, budget)[0]
                    assert plain[:3] == observed[:3]
                    deltas.append(observed[3] - plain[3])
                assert deltas[0] * 2 == deltas[1]
                row.append(deltas[0])
            rows.append(row)
    return "tag amount elf cu " + " ".join(metrics), rows


def profiled_pair(tag):
    # Expand the actual checked source as usual. Markers are diagnostic
    # no-ops. A separate compiler instance emits only an observation at a
    # marker. No real program statement is altered.
    path = base.parent / "src" / ("deposit_v16.root" if tag == 3 else "withdraw_v16.root")
    sites = ("require market.magic", "require market.mode == 0", "if market.stale_slots",
             "var packed:", "require market.group", "var claims:", "require portfolio.present",
             "var bits:", "require portfolio.closing <=", "let vault_before:" if tag == 3
             else "require portfolio.active == 0", "require data_len(market) ==",
             "invoke(spl")
    positions = []
    lines = []
    marker = "777777"
    raw = source(path)
    assert marker not in raw
    for line in raw.splitlines():
        if line.strip().startswith(sites):
            positions.append(next(prefix for prefix in sites if line.strip().startswith(prefix)))
            indent = line[:-len(line.lstrip())]
            lines.append(indent + "require tag == tag else " + marker)
        lines.append(line)
    assert tuple(positions) == sites, positions
    traced = "\n".join(lines) + "\n"

    class Observation(Compiler):
        def statement(self, words):
            if words[0] == "require" and words[-1] == marker:
                if self.observe:
                    # sol_log_compute_units_ only writes r0. Reinstate the
                    # live input pointer just like the other syscall sites.
                    self.emit(0x85, imm=0x52ba5096)
                    if self.reg_input:
                        self.load(0, 10, self.in_data)
                return
            super().statement(words)

    def compile_one(text, observe=False, marked=False):
        if not marked:
            return dispatch.bundle([(tag, text)], outline=True, errors=ERRORS)
        Observation.observe = observe
        with patch.object(dispatch, "Compiler", Observation):
            return dispatch.bundle([(tag, text)], outline=True, errors=ERRORS)

    bare = compile_one(raw, False)
    assert bare == compile_one(traced, marked=True), "bare observations changed generated program"

    class Unoptimized(Compiler):
        def __init__(self, program):
            super().__init__(program, optimize=False)

    traced_code = compile_one(traced, observe=True, marked=True)
    with patch.object(dispatch, "Compiler", Unoptimized):
        plain = compile_one(raw, False)
    return bare, traced_code, plain


def duplicate_check(tag):
    """Counterfactual. Add a full, read-only check of the final portfolio.
    Never remove a validation. This separate single-route ELF is never the candidate.
    """
    path = base.parent / "src" / ("deposit_v16.root" if tag == 3 else "withdraw_v16.root")
    raw = path.read_text(encoding="utf8")
    names = ("identity", "views", "receipt")
    validation = "\n".join((path.parent / (name + ".inc")).read_text(encoding="utf8") for name in names)
    # Bind both copies in separate lexical scopes, including Deposit
    # where the initial checks also cover zero. The guard is tautological.
    if tag == 3:
        block = '\n'.join(f'include "{name}.inc"' for name in names)
        assert raw.count(block) == 1
        raw = raw.replace(block, 'if tag == 3\n' + block + '\nend')
    marker = '    include "market_capacity.inc"'
    assert raw.count(marker) == 1
    traced = raw.replace(marker, "\n".join("    " + line for line in validation.splitlines()) + "\n" + marker)
    return dispatch.bundle([(tag, source(path, text=traced))], outline=True, errors=ERRORS)


def diagnostics(probe, samples, hashes):
    """Runs with a different binary are diagnostics, never release costs."""
    stages, tests, duplicates = [], [], []
    states = dict(history(2))
    from check_v16_contract import cases, aggregate_cases
    for target in (3, 4):
        bare, traced, plain = profiled_pair(target)
        double = duplicate_check(target)
        for label, elf in (("single", bare), ("probe", traced), ("plain", plain), ("twice", double)):
            hashes.append([label + str(target), len(elf), digest(elf)])
        for matrix in (cases, aggregate_cases):
            for group, name, state, flag in matrix(states):
                if flag == "wrong_pda" and target != 4:
                    continue
                for amount in (0, 7):
                    reference = run(original, state, target, amount, flag)
                    observed = run(bare, state, target, amount, flag)
                    repeated = run(double, state, target, amount, flag)
                    assert reference[2][1:] == observed[2][1:] == repeated[2][1:]
                    duplicates.append([group, name, target, amount, reference[1], observed[1], repeated[1],
                                       observed[:3] == repeated[:3], observed[:3] == reference[:3],
                                       repeated[:3] == reference[:3], reference[3], observed[3], repeated[3]])
        for attrs, state in samples:
            capacity, fee, stage, tag, amount, limit = attrs
            if tag != target or capacity != 2 or fee:
                continue
            ref = run(original, state, tag, amount, limit=limit)
            variants = [run(elf, state, tag, amount, limit=limit) for elf in (bare, plain, double)]
            tests.append([*attrs, ref[1], ref[3], *(v for r in variants for v in (r[3], r[:3] == ref[:3]))])
            if ref[1] or amount != 7 or (stage not in ("insured", "open0", "open1")
                                         and not stage.startswith("span")):
                continue
            assert all(r[:3] == ref[:3] for r in variants)
            for lang, elf, release in (("Rust", probe, ref), ("Rootbit", traced, variants[0])):
                obs, markers, _ = measure(elf, state, tag, amount, limit)
                assert obs[:3] == ref[:3]
                if lang == "Rust":
                    assert len(markers) == 29 and markers[0] - markers[1] == 101
                    points = (5, 6, 7, 9, 12, 14, 15, 16, 18, 19, 27, 28)
                    # Both calls to validate_with_market should have the same
                    # measured inner region for these no-loss transfers.
                    assert markers[11] - markers[17] == markers[20] - markers[26]
                    cost = 101
                else:
                    assert len(markers) == 12
                    points = (0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 10, 11)
                    # Unlike Rust, each marker also restores the input register.
                    cost = 102
                start = limit or 200000
                entry = start - markers[points[0]] - (points[0] + 1) * cost
                parts = [markers[i] - markers[j] - cost * (j - i)
                         for i, j in zip(points, points[1:])]
                tail = obs[3] - (start - markers[-1])
                residual = release[3] - (entry + sum(parts) + tail)
                assert residual == release[3] - (obs[3] - len(markers) * cost)
                stages.append([*attrs, lang, release[3], obs[3], len(markers), cost,
                               entry, *parts, tail, residual])
    assert len(duplicates) == 678
    return stages, tests, duplicates


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser()
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("integrated", type=Path)
    parser.add_argument("--c13", type=Path)
    parser.add_argument("--probe", type=Path)
    parser.add_argument("--expected-integrated")
    args = parser.parse_args()
    integrated = args.integrated.read_bytes()
    assert digest(original) == ORIGINAL
    if args.expected_integrated and digest(integrated) != args.expected_integrated:
        raise ValueError("integrated binary changed")
    directory = out / ("attribution-" + digest(integrated)[:12])
    directory.mkdir(exist_ok=True)
    binaries = {"integrated": integrated, "pair": build(), "private": build(outline=False)}
    if args.c13:
        frozen = args.c13.read_bytes()
        assert digest(frozen) == C13
        binaries["c13"] = frozen
    hashes = [[k, len(e), digest(e)] for k, e in {"rust": original, **binaries}.items()]
    print("artifacts", hashes, flush=True)
    workload = list(fixtures())
    assert len({t for t, _ in workload}) == len(workload) == 222
    columns = "capacity fee stage tag amount explicit_limit"
    rows = ordinary(binaries, workload)
    emit(directory, "receipts", columns +
         " equal successful rust integrated rust_error integrated_error rust_before rust_inner rust_after" +
         " integrated_before integrated_inner integrated_after" +
         "".join(f" {key} {key}_equal" for key in binaries if key != "integrated"), rows)
    normal = [r for r in rows if not r[2].startswith("span") and not r[5]]
    rowsummary("original histories, default, nonzero successes", normal)
    print("differences", Counter(r[2] for r in rows if not r[6]), flush=True)
    emit(directory, "sensitivity", *sensitivities({"rust": original, "integrated": integrated}, workload))
    if args.probe:
        probe = args.probe.read_bytes()
        hashes.append(["rust_probe", len(probe), digest(probe)])
        stages, tests, doubles = diagnostics(probe, workload, hashes)
        emit(directory, "regions", columns +
             " language release_cu probe_cu markers calibrated_charge entry config token_pda views" +
             " scalar domains payout legs close writes recheck shape transfer_return residual", stages)
        emit(directory, "controls", columns +
             " rust_error rust single single_equal plain plain_equal twice twice_equal", tests)
        emit(directory, "duplicate", "group case tag amount rust_error single_error twice_error"
             " same single_equal twice_equal rust single twice", doubles)
        print("recheck", Counter((r[7], r[8], r[9]) for r in doubles))
        print("diagnostic disagreements", Counter(r[2] for r in tests if not all(r[9::2])))
    emit(directory, "hashes", "variant bytes sha256", hashes)
    # Never silently turn a compute-limit difference into a match.
    if any(not r[6] or not all(r[19::2]) for r in rows) or (args.probe and any(not all(r[7:10]) for r in doubles)):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
