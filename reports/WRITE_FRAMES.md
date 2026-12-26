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
| Total | 263 | 3 |

These are 266 static sites across sixteen sources, including alternative
profiles. A loop reuses its local proof at each iteration. Two compiler
modes check the same sites twice. A physical store covers eight bytes,
including for a narrow field update. A 128-bit update has two stores.

Set `ROOTBIT_HOME` to [Rootbit at ce28518](https://github.com/SrMessiSOL/rootbit/blob/ce28518718a2216a30cd66786b76a5ebc5136750/scale/RECORD_FRAMES.md),
install the pinned solver from its `tools/security/z3.lock`, then run
`python -I tests/check_write_frames.py`. No Rust program or RPC is required.

Of the 263 words, 258 implement 180 checked field assignments. Five raw
word stores in initialization and three clears carry only a byte-range
guarantee. Both the captured slot and field value are assumed correct.
The record checker verifies the packed member position and masks. A wide
write must preserve the high bytes until its second half executes.

Run `python -I tests/check_linked_frames.py` for the [post-link checks](https://github.com/SrMessiSOL/rootbit/blob/ce28518718a2216a30cd66786b76a5ebc5136750/scale/LINKED_FRAMES.md).
They replay the exact build options on ten linked profiles, including the
109 keeper stores and the 71 external and paired observation stores. A
shared site appearing in different profiles does not add a source-level
operation. A split write that cannot be mapped is rejected.

Valid entry, scalar evaluation and disjoint backing storage remain premises.
Financial arithmetic and rollback need [separate tests](ACCOUNTING.md).
