# Compute boundaries in paired recovery

## Expected behavior

Keep all 14 books configured. Vary the number of positions from one to
fourteen, trade instrument zero last and always select it for the exit.
From a public shutdown, test partial reduction, full reduction and a
duplicate full reduction. Separately resolve the two portfolios after the
full reduction and pay both destinations. For each sequence compare the
atomic transaction with each instruction sent separately under the same
signed compute limit. Preserve fees, CPI traces, error indices and account
rollback. Keep this experiment out of the strict equivalence total.

Use the existing signed transaction runner and the same linked image.
Vary only the signed compute limit between two runs of a given sequence.
The final row must reproduce the two frozen 14-position controls exactly.

## Results

The [sweep](../tests/check_cycle_budget.py) fixes the allocation and the
active market size at 14. All trades, shutdown and resolution pass through
the public ABI. The selected instrument is always the last stored leg.
The payout sequence begins after removing that leg, so the portfolios
then contain one fewer position than the initial count in this table.

| Signed CU | Atomic sequence | First initial count with a full-meter Rust abort | Rust result at and above that count | Rootbit result |
|---:|---|---:|---|---|
| 1,400,000 | Three reductions | 10 | Aborts in instruction 3 at 10, then 2 at 11 to 14 | Custom 18 in instruction 3 |
| 1,400,000 | Two payouts | 13 | Aborts in instruction 2 after one token CPI | Both payouts commit |
| 1,100,000 | Three reductions | 8 | Aborts in instruction 2 | Custom 18 in instruction 3 |
| 1,100,000 | Two payouts | 11 | Aborts in instruction 2 after one token CPI | Both payouts commit |

The compute-limit instruction occupies index zero. Each reported abort
is `ProgramFailedToComplete` with measured consumption equal to the signed
limit. Below each threshold the full receipts agree. At 1,400,000 CU the
last agreeing Rust reductions consume 1,334,345 CU and the last agreeing
payouts consume 1,295,916 CU. At 1,100,000 CU those values are 1,092,544
and 1,053,695 CU. These thresholds apply to these histories and this
runtime. Under the [CU policy](CU_EQUIVALENCE.md), the generic error
leaves the cause ambiguous even at the limit. Only a runtime
`ComputationalBudgetExceeded` at that limit would confirm exhaustion.
The live comparator checks the exact classification independently of
receipt equality and reports signed CU deltas.

The 2,262,296-byte Rootbit image reached at most 146,651 CU for the
atomic reductions and 72,663 CU for the atomic payouts in this sweep.
Rootbit stayed within both budgets on every row.

Both programs roll back the atomic reduction transaction apart from
the fee. Rootbit reaches the duplicate reduction and reports the protocol
error. Rust aborts with a full meter in the affected rows. The payout difference
changes committed balances. Rust records the first token invocation but
rolls it back. Rootbit records two transfers and commits both.

Each instruction issued separately fits even at 1,100,000 CU. With 14
positions Rust uses 1,010,495 CU for the partial reduction, 768,435 for
the full reduction and 161,302 for the rejected repeat. The separate
payouts use 777,266 and 777,265 CU. Splitting confirms the economic
transitions while changing signatures, fees and rollback boundaries.
It cannot establish equivalence of the original signed transactions.

## Regression contract

There are 56 atomic receipts in 266 auxiliary observations including
setup and isolated steps. The 18 differing atomic outcomes include both
previously recorded controls at 14 positions. Seven occur at 1,400,000 CU
and eleven at 1,100,000 CU. These do not increase the public equivalence
count. The original [controls](../tests/check_recover_exit.py) still
pin the two signed messages and all four receipts.

With the Rust build present, compare signed bytes, fees, error position,
tracked account data and all inner instructions. Check the exact rollback,
the consumed limit and the executed CPI prefix for each documented
exception. For successful payouts compare the resulting accounts excluding
the fee payer and resolve CPI indices to actual account keys across messages.

The Rust digest is
`e23f93739ca143f4482ff35ff6bb780e508c24a1176e1a2dd35ce415eb0e895e`.
It includes labels, slot, limit, pre-state hashes, wire bytes, fees, errors,
post-state hashes and raw inner instructions. CU readings stay outside
this receipt digest. Offline replay requires the expected Rootbit outcomes
and reconstructs the Rust rollback frames at precisely the listed indices,
using the same signed transaction, the charged fee and the appropriate CPI
prefix. This validates the frozen receipts without remeasuring Rust.

Run `python -IB tests/check_cycle_budget.py build --reference-only` for
the Rust control, `python -IB tests/check_cycle_budget.py build` for both
programs or omit `build` for the offline replay.
