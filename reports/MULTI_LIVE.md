# Two live positions through one crank layout

## Observable contract

Start two matched portfolios from empty addresses and open two positions
against authenticated marks. Push both adverse marks in a single slot.
One pair of observations must refresh both open positions in the same
transaction. The portfolio loses the sum of the two rounded-up debits.
Each debit belongs to its own instrument and side. The vault and the
other portfolio remain byte-identical. Reversing the observation hints
must not select a different liquidation leg or change any account.

Compare two continuations from that state. Refresh the peer against both
new prices and independently floor each gain. Alternatively, where the
first certificate is below maintenance, use the same pair instruction to
reduce the engine-selected position until the combined requirement fits
its remaining capital. Require minimal reduction, an identical second
position and an unchanged peer. An error after revaluation or liquidation
must undo all prior writes except for the transaction fee.

## Design

Use the existing two-observation wire layout. Branch on the target's
verified active bitmap and retained book state. Check both physical
records with typed views in a bounded loop, never by replacing a reference
portfolio. The public clock and stored marks determine prices. Limit the
initial profile to fresh two-leg trades at a common opening price, one
slot of unclipped movement, zero funding and zero liquidation fee. Require
both price moves to be adverse for the first target. Existing paired
observations on empty portfolios must keep their recorded digest.

## Results

The [replay](../tests/check_multi_live.py) starts eight histories with
two empty portfolios. Two matched positions can occupy nonadjacent
instruments, including slots 4 and 13 in a 32-slot allocation with 14
configured instruments. Both participants take turns as the debtor.
The first two histories open the same exposures in opposite orders.
Reordering the hints preserves every account. Reordering the trades
changes the first portfolio leg and therefore the liquidation choice.

| Histories | Cases |
|---|---:|
| Both prices move and both losses post together | 8 |
| Separate continuation realizing both peer gains | 8 |
| Deficit cured by reducing the first leg | 4 |
| First leg closed with the second still below maintenance | 2 |
| Solvent after repricing | 2 |

The table describes overlapping checks. The pinned Rust transcript
has 120 observations, with 90 commits and 30 rollbacks. Its SHA-256 is
`2e77b5bd5710efc06761efc002eec40d7d3f0b56c3447e347db9b04076309d10`.
The same linked program retained all 192 earlier external and paired
observation results. A separate 36 rejection checks change one local
state at a time, including moving credit and backing to the opposite
domain while preserving their totals. They contribute no Rust receipts.

Each leg's debit is rounded up, while its peer gain is rounded down.
One history crystallizes 3,679,217 atoms and credits 3,679,215. The two
remaining atoms stay in their original backing domains. Under the
admitted 100% maintenance rate and zero liquidation fee, the maximum
remaining quantity is the floor of the capital left after reserving the
second leg's requirement, scaled by one million and divided by the first
mark. The tests check that one additional atom would exceed capital.

When even the second leg consumes all available capital, closing the
first leg freezes the peer's final price accumulator, advances its reset
epoch and preserves the outstanding portfolio deficit. The second leg
retains its original 144 bytes in either liquidation path. This experiment
stops at that point. It does not claim the remaining debt was cured.

## Admission and limits

- Exactly two occupied legs opening at 1,000,000 with zero prior funding,
  realized flows and claims. Both instruments must use authenticated marks.
  The position quantities are at most 1,000,000,000. The first target
  must cover both losses from principal. Mark movement is bounded to one
  slot and 100% of the starting price.
- Both margin rates are 100%. The checked quantities, new notionals and
  retained partial notional must clear the absolute floor. A partial
  close must keep the peer factor at or above one tenth. Ordinary trading
  fees apply. The liquidation fee is zero.
- Liquidation and realizing peer gains are separate continuations of the
  debtor's fresh certificate. Mixed gain and loss legs on the same target,
  a stale certificate after peer refresh, subsequent rounds of liquidation
  and settlement of the surviving leg remain open.

The [handler](../src/multi_live_v16.root) uses the original selector,
16-byte message and three accounts. Both compiler modes recover 74 dynamic
word sites in 48 typed assignments. No instruction tag or compiler
special case was added. With the [economic program environment](ECONOMIC_CYCLE.md#reproduce)
run `python -I tests/check_multi_live.py` to replay locally. Add `build`
to compare the same signed transactions with the pinned Rust program.
