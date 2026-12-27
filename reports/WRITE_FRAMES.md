# Memory checks for V16 handlers

## Contract

Keep the serialized length, declared header, other accounts and every byte
outside the physical destination unchanged after each runtime write. A
failure of either unsigned bounds guard exits with error 13 before that
standalone store. A tail clear only touches the suffix. A terminal
[account closure](PORTFOLIO_CLOSE.md) has a separate contract covering
both balances, the full data range and the length. Check every site
even when another operation immediately replaces the same bytes.

## Evidence

The [CI driver](../tests/check_write_frames.py) expands the includes in each
standalone source under `src` and inspects its Rootbit IR capabilities. It
requires an exact inventory, an accepted proof at every site and the same
ELF digest as an ordinary compilation with compact arithmetic enabled.
The optimized build also uses register allocation. The allocator keeps
every instruction inside a dynamic write interval in the caller.
Both compiler modes must pass.

| Source | Word stores | Clears |
|---|---:|---:|
| init_market_dynamic_v16 | 26 | 1 |
| ledger_sync_v16 | 0 | 1 |
| ledger_topup_v16 | 0 | 1 |
| multislot_trade_v16 | 14 | 0 |
| position_trade_v16 | 18 | 0 |
| configure_auth_mark_v16 | 10 | 0 |
| push_auth_mark_v16 | 5 | 0 |
| crank_v16 | 12 | 0 |
| close_resolved_v16 | 10 | 0 |
| liquidate_v16 | 26 | 0 |
| active_crank_v16 | 38 | 0 |
| distress_v16 | 48 | 0 |
| configure_hybrid_v16 | 25 | 0 |
| hybrid_crank_v16 | 15 | 0 |
| single_crank_v16 | 8 | 0 |
| pair_crank_v16 | 8 | 0 |
| cycle_trade_v16 | 18 | 0 |
| cycle_push_v16 | 5 | 0 |
| cycle_active_v16 | 38 | 0 |
| cycle_close_v16 | 10 | 0 |
| cycle_recovery_shutdown_v16 | 6 | 0 |
| cycle_recovery_forfeit_v16 | 24 | 0 |
| cycle_recovery_crank_v16 | 48 | 0 |
| multi_live_v16 | 82 | 0 |
| many_live_v16 | 67 | 0 |
| peer_exit_reduce_v16 | 36 | 0 |
| peer_exit_reset_v16 | 2 | 0 |
| recover_exit_force_v16 | 10 | 0 |
| fee_backing_v16 | 4 | 0 |
| authority_market_v16 | 20 | 0 |
| authority_asset_v16 | 20 | 0 |
| Total | 653 | 3 |

The additional close_portfolio_v16 source has one terminal close.
That gives 657 static sites across 32 sources, including alternative
profiles. A loop reuses its local proof at each iteration. Two compiler
modes check the same sites twice. A physical store covers eight bytes,
including for a narrow field update. A 128-bit update has two stores.

Set `ROOTBIT_HOME` to [Rootbit at 79cc74e](https://github.com/SrMessiSOL/rootbit/blob/79cc74e3c95326629f2ccaab8fb77df39a5722ed/scale/RECORD_FRAMES.md),
install the pinned solver from its `tools/security/z3.lock`, then run
`python -I tests/check_write_frames.py`. No Rust program or RPC is required.

Of the 653 words, 648 implement 442 checked field assignments. Five raw
word stores in initialization and three clears carry only a byte-range
guarantee. Both the captured slot and field value are assumed correct.
The record checker verifies the packed member position and masks. A wide
write must preserve the high bytes until its second half executes.

Run `python -I tests/check_linked_frames.py` for the [post-link checks](https://github.com/SrMessiSOL/rootbit/blob/79cc74e3c95326629f2ccaab8fb77df39a5722ed/scale/LINKED_FRAMES.md).
They replay the exact build options on 18 linked profiles, including the
109 keeper stores and the 71 external and paired observation stores.
Both economic variants contain 471 sites, including 461 typed words
in 325 assignments. The tag 8 transfer, clear and resize constitute
one terminal site. Each digest must match the corresponding replay.
CI also checks that sharing results in a smaller executable. A
shared site appearing in different profiles does not add a source-level
operation. A split write that cannot be mapped is rejected.

Valid entry, scalar evaluation and disjoint backing storage remain premises.
Financial arithmetic and rollback need [separate tests](ACCOUNTING.md).
