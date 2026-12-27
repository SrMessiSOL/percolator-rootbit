"""Check every standalone V16 source that emits a dynamic write."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from toolchain import use_rootbit
use_rootbit()

from rb import ir
from rb.compiler import compile_program
from rb.project import source
from tools.check_writes import check_writes
from tools.check_records import check_records


# Review changes to the number of physical sites even if both builds agree.
EXPECTED = {
    "authority_asset_v16": (20, 0),
    "authority_market_v16": (20, 0),
    "close_portfolio_v16": (0, 0),  # One terminal close checked independently below.
    "init_market_dynamic_v16": (26, 1),
    "ledger_sync_v16": (0, 1),
    "ledger_topup_v16": (0, 1),
    "multislot_trade_v16": (14, 0),
    "position_trade_v16": (18, 0),
    "configure_auth_mark_v16": (10, 0),
    "push_auth_mark_v16": (5, 0),
    "crank_v16": (12, 0),
    "close_resolved_v16": (10, 0),
    "liquidate_v16": (26, 0),
    "active_crank_v16": (38, 0),
    "distress_v16": (48, 0),
    "hybrid_crank_v16": (15, 0),
    "configure_hybrid_v16": (25, 0),
    "pair_crank_v16": (8, 0),
    "single_crank_v16": (8, 0),
    "cycle_trade_v16": (18, 0),
    "cycle_push_v16": (5, 0),
    "cycle_active_v16": (38, 0),
    "cycle_close_v16": (10, 0),
    "cycle_recovery_shutdown_v16": (6, 0),
    "cycle_recovery_forfeit_v16": (24, 0),
    "cycle_recovery_crank_v16": (48, 0),
    "multi_live_v16": (82, 0),
    "many_live_v16": (67, 0),
    "peer_exit_reduce_v16": (36, 0),
    "peer_exit_reset_v16": (2, 0),
    "recover_exit_force_v16": (10, 0),
    "fee_backing_v16": (4, 0),
}


def main():
    found = {}
    for path in sorted((HERE.parent / "src").glob("*.root")):
        text = source(path)
        blob = ir.encode(text)
        if not ir.header(blob)[1] & (ir.ZERO_TAIL | ir.TAIL_STORE | ir.CLOSE_OWNED):
            continue
        for optimized in (False, True):
            report = check_writes(text, optimize=optimized, compact_math=True, register_alloc=True)
            image, _ = compile_program(blob, optimize=optimized, compact_math=True, register_alloc=True)
            if sha256(image).hexdigest() != report["elf_sha256"]:
                raise ValueError(f"tracing changed {path.name}")
            kinds = Counter(site["kind"] for site in report["sites"])
            if kinds["close"]:
                if path.stem != "close_portfolio_v16" or kinds != {"close": 1}:
                    raise ValueError(f"review closure for {path.name}")
                check_closure(report["sites"][0])
                found[path.stem] = (0, 0)
                print(path.name, "optimized" if optimized else "plain", kinds, report["elf_sha256"])
                continue
            counts = (kinds["word"], kinds["clear"])
            if path.stem == "close_portfolio_v16":
                raise ValueError("missing portfolio close")
            if counts != EXPECTED.get(path.stem):
                raise ValueError(f"review write sites for {path.name} {kinds}")
            if counts[0]:
                fields = check_records(text, optimize=optimized, compact_math=True, register_alloc=True)
                if fields["elf_sha256"] != report["elf_sha256"]:
                    raise ValueError("record and word builds differ")
                members = [pc for field in fields["assignments"] for pc in field["pcs"]]
                raw = [s["pc"] for s in fields["word_only"]]
                expected_raw = counts[1] + (5 if path.stem == "init_market_dynamic_v16" else 0)
                if len(raw) != expected_raw or sorted(members+raw) != [s["pc"] for s in report["sites"]]:
                    raise ValueError(f"incomplete field verification for {path.name}")
            found[path.stem] = counts
            print(path.name, "optimized" if optimized else "plain", counts, report["elf_sha256"])
    if found != EXPECTED:
        raise ValueError(f"incomplete write inventory {found}")


def check_closure(site):
    expected = ("close", "portfolio", "market", "closer", "wallet", 9419)
    if tuple(site[k] for k in ("kind", "account", "recipient", "signer", "authority", "header")) != expected:
        raise ValueError("unexpected portfolio close contract")
    credit, debit, length = site["stores"]
    if not credit < debit < site["pc"] < length:
        raise ValueError("unexpected transfer, clear or resize order")


if __name__ == "__main__":
    main()
