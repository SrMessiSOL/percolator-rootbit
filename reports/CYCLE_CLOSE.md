# A single settlement path for V16

## Expected behavior

Keep the original two-account ResolveMarket and seven-account CloseResolved
messages. Use ordinary checked record views and select the settlement
case by market and portfolio state. Never retry with principal alone after
a claim check fails. Resolve once, freeze time, detach held legs, release
the correct amount from custody, and leave insurance and other users intact.
The second payment attempt must not transfer again. Both closing orders must
converge on the same paid state. A failed later instruction reverses earlier
payments in that transaction.

Keep the manual multi-leg histories and the one-slot backed winner histories
as independent reference controls. For a fully liquidated matched pair the
target has already lost its position. Materialize the peer's final gain from
its stored quantity and the frozen final accumulator. Its source bucket must
cover that gain and its payment must consume that bucket exactly once. Require
zero funding, one move from zero K, no open debts or liens, and full backing.
Treat a partial reduction separately. Record any reference rejection with
the original error and retain the rollback.

The previous sources both accept the same selector, length and account
count. They cannot coexist by routing on message metadata alone. Share
validation and token transfer, and branch on the checked state of the book.
No compiler condition should mention a market, account name or price.

## Decisions and evidence

Tags 19 and 24 reuse the existing resolve and direct reserve handlers.
Tag 30 uses one checked program. The older principal and claim programs
retain byte-identical expanded sources. Static nonzero slots still clear
the matching open interest, stored position count and weight through typed
views. The selected side determines which three fields change. The opposite
side and every other slot stay untouched. Both compiler modes recover six
possible field assignments at ten dynamic store PCs. The small linked image
also has ten such PCs, all in tag 30.

The authenticated profile requires a single instrument. An existing positive
claim pays only after both positions have detached. A full liquidation instead
leaves one side in ResetPending and the peer's pre-reset position attached.
The peer can close in either order with the debtor. Its positive gain is
`floor(weight * final_K / 10^21)`. The source must equal the corresponding
ceiling scaled by `10^12`. Payment consumes the gain and leaves any rounding
atom in the same source. It updates the credit and market epochs while
preserving insurance.
Replaying either close gives no second transfer.

For a partial liquidation let `n` be the original basis and `q` the reduced
interest, with `0 < q < n <= 10^9`. The debtor retains the reduced position.
Its settled loss uses the original basis and rounds up. The peer retains
basis `n` at factor `floor(q * 10^15 / n)`. We check this identity and the
draining threshold. Rust's `clear_resolved_close_leg` calls `kernel_clear_leg`,
which subtracts the stored basis from effective open interest outside a
prior reset epoch. On the peer this underflows. Both programs report
`Custom(25)` before or after paying the debtor. A transaction attempting both
closes rolls back the first transfer. All five histories leave one peer
without a successful withdrawal on that resolved branch. A separate
[voluntary reduction](PEER_EXIT.md) tests what can happen before resolution.

## Admission and bounds

A separate partial handler duplicated validation and exceeded the unoptimized
instruction limit. Sharing the same typed book transition across ordinary
and reduced legs brings the standalone program with the rounding checks
to 237,264 bytes without optimization and 204,568 with optimization.
No compiler rule changed for
settlement. The original full configuration validator remains in each older
program. The combined handler accepts a narrower sufficient subset of it.

- Funding and minimum liquidation fee are zero. The maintenance floor is at
  most `10^9`. Positive move and horizon imply `0 < step = move * dt <= mm`
  where `mm` is the maintenance rate in basis points.
- The floor endpoint `e = ceil(floor * 10000 / mm)` is at most `10^13`.
  The exact integer slack is `floor - ceil(e * step / 10000)`. When the
  cap exceeds that slack the same upper quote and fee check applies. The
  largest product in the quote or fee calculation is at most `2 * 10^17`.
- Full margin with zero fee needs no floor search. Otherwise require a
  positive gap `g = mm - step - ceil((10000 + step) * fee / 10000)` and
  `(e + 1) * g >= 30000`. The two search bounds in the full validator are
  `ceil(30000 / g)` and `ceil(20000 / (mm - step))`. The first dominates
  the second and both lie at or below `e + 1`. The search interval is empty.

Accounts requiring the general interval search, nonzero funding, open debt
or liens, and multiple simultaneous marked settlement instruments remain
outside this profile. The frozen peer branch assumes a single matched pair,
one move from zero K and no provider surplus. No claim is made for arbitrary
account images, arbitrary compute limits or every reachable economic state.

## Reproduction

With the pinned environment, run `python -IB tests/check_cycle_close.py build`
for live comparisons, add `--reference-only` to reproduce the Rust digests,
or omit `build` for the frozen replay. The small linked control includes
tags 19, 24 and 30. Its crank inputs come from the pinned Rust program or the
existing offline liquidation profiles. Passing `check_economic.recipe` to
`check_cycle_close.main` also executes the cranks on the same linked image.
The separate economic history test starts from empty accounts.

| Compared histories | Committed | Reverted |
| --- | ---: | ---: |
| Six backed claim cases, including reserve instructions | 60 | 66 |
| Six full liquidations and both payment orders | 60 | 6 |
| Five reductions including capped fee, rounding and drain | 15 | 15 |

All 222 records matched the pinned Rust transcript in both the small
settlement and complete economic images. The comparison covers wire bytes,
fees, errors, complete ordered account vectors and inner instructions.
Compute use is excluded. The 70 manual settlement cases also retained their
previous digest. Separate local controls change the final accumulator,
epoch, basis, backing, factor, interest or loss. Each must reject before any transfer.
These altered images contribute no observations to the Rust digests.
