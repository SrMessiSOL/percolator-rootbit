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

The earlier 2,262,296-byte Rootbit control reached at most 146,651 CU for the
atomic reductions and 72,663 CU for the atomic payouts in this sweep.
The [30-tag image](ECONOMIC_CYCLE.md) reaches at most 132,934 CU for
the atomic reductions and 58,515 CU for the atomic payouts. The 31-tag
image with register allocation peaks at 127,171 and 57,303 CU respectively.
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

## Separate preflight contract

After the original 266 observations and their digest have passed, classify
each of the 18 disagreements with the existing paired limit comparator.
Keep the original verdict even when a newly signed message would match.
Two different rejections should never trigger a retry. A one-sided
payout at the ceiling remains blocked. Below the ceiling, require both
images to commit at the maximum and again at the exact proposed limit.
Keep the same snapshot, blockhash, signers, instructions, fee and ordered
token transfers. Only the signed compute limit and its signature may
change. Run this diagnostic locally without submitting any transaction.

For the two rebuildable payouts, use the reference transaction's measured
consumption as a hypothesis for a sufficient limit. Re-sign the same
application calls at that limit and one CU below it. Check whether the two
adjacent budgets bracket a transition on the frozen snapshot. Preserve the
planner's proposals, all original outcomes and the separate receipt digest.
These probes must remain outside the comparison totals and must never
infer a general minimum from a single history.

## Preflight results

The [paired comparator](../tests/budget_compat.py) returns `different`
for all 12 reduction failures. Both programs reject those transactions
and the exact errors differ. There is no successful outcome to preserve
by adjusting a limit. No new transaction is proposed in those cases.

| Initial positions | Original signed CU | Payout plan | Rust CU at ceiling | New signed CU |
|---:|---:|---|---:|---:|
| 11 | 1,100,000 | Rebuild | 1,172,775 | 1,290,053 |
| 12 | 1,100,000 | Rebuild | 1,295,916 | 1,400,000 |
| 13 or 14 | 1,100,000 | Blocked at ceiling | 1,400,000 | — |
| 13 or 14 | 1,400,000 | Already at ceiling | 1,400,000 | — |

The four blocked payouts remain incompatible. For the other two,
the comparator takes the higher of the successful CU readings at the
ceiling, adds 10% rounded up and caps the result at 1,400,000. It
simulates the exact proposal even when the proposal itself is the
ceiling. Both programs then commit the two transfers with the same
accounts and fee as the original successful side. A new signed
transaction would be required. The original 18 discrepancies stand.

With Rust available the diagnostic replays every requested limit in
the pinned VM. The offline path requires the independent Rust frame
digests and CU readings for all five distinct rechecks. It reconstructs
the reference with a newly signed fixture transaction and verifies
each full receipt digest. Rootbit executes six rechecks including the
second ceiling test for 12 positions. Signature bytes are compared with
the exact expected serialization of the original application calls
under each budget. The two corrected messages are simulations only.

## Adjacent signed limits

For each rebuildable payout, two extra simulations per image probe the
reference consumption measured at the ceiling and one CU below it.
These probes run after the paired planner. They leave its 10% margin,
its cap and all 18 original disagreements unchanged.

| Initial positions | Rust rollback at CU | Rust commit at CU | Planner proposal | Proposal above observed commit |
|---:|---:|---:|---:|---:|
| 11 | 1,172,774 | 1,172,775 | 1,290,053 | 117,278 |
| 12 | 1,295,915 | 1,295,916 | 1,400,000 | 104,084 |

Rust consumes the entire limit at both adjacent values. At the higher
value both images commit with identical signed bytes, fees, tracked
accounts and two token invocations. At the lower value Rootbit still
commits. Rust returns `ProgramFailedToComplete` at instruction 2 and
rolls back both payments, retaining only the 5,000-lamport fee. The
failed trace already contains both token calls. The original failure
at 1,100,000 CU contains just the first call. A trace of both calls is
therefore insufficient evidence of payment.

The four reference frame digests are frozen separately from the sweep
and the planner. Offline reconstruction uses the original rollback
accounts, the successful pair of token calls and a fresh signature for
each limit. Rootbit runs at each exact limit without a pinned CU cost.
These adjacent transitions describe the pinned runtime and snapshots.
They establish a local lower boundary for each observed success. They
neither prove monotonic behavior at other budgets nor classify the
generic failure as confirmed exhaustion.
