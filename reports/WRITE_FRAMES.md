# Memory checks for V16 handlers

## Contract

Keep the serialized length, declared header, other accounts and every byte
outside the physical destination unchanged after each runtime write. A
failure of either unsigned bounds guard exits with error 13 before that
standalone store. A full clear only touches the suffix. Check every site
even when another operation immediately replaces the same bytes.

## Evidence

The [CI driver](../tests/check_write_frames.py) expands the includes in each
standalone source under `src` and inspects its Rootbit IR capabilities. It
requires an exact inventory, an accepted proof at every site and the same
ELF digest as an ordinary compilation. Both compiler modes must pass.

| Source | Word stores | Clears |
|---|---:|---:|
| init_market_dynamic_v16 | 26 | 1 |
| ledger_sync_v16 | 0 | 1 |
| ledger_topup_v16 | 0 | 1 |
| multislot_trade_v16 | 14 | 0 |
| position_trade_v16 | 18 | 0 |
| Total | 58 | 3 |

These are 61 static sites across five sources, including alternative
profiles. A loop reuses its local proof at each iteration. Two compiler
modes check the same sites twice. A physical store covers eight bytes,
including for a narrow field update. A 128-bit update has two stores.

Set `ROOTBIT_HOME` to [Rootbit at f2acc12](https://github.com/SrMessiSOL/rootbit/blob/f2acc1285eff1ca4094a5956d1332cdcb094d071/scale/WRITE_FRAMES.md),
install the pinned solver from its `tools/security/z3.lock`, then run
`python -I tests/check_write_frames.py`. No Rust program or RPC is required.

The frame proof assumes a valid account on entry, correct register inputs
and disjoint backing storage. It covers the standalone ELF before dispatch
rewriting. It cannot establish which asset should change, a correct
bit mask, collateral sufficiency, margin accounting, transactional rollback
or equivalence of the linked bundle. The [Rust comparisons](POSITIONS.md)
exercise the combined program separately.
