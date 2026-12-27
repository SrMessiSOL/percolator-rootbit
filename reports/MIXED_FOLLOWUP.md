# Continuing a mixed two-leg refresh

## Observable contract

Start from empty addresses, open two trades, move both marks, and refresh
a portfolio so that one leg loses and one gains. Keep earlier funding
payments, claim backing, collateral, vault balances and instrument identity
intact when repeating a same-slot observation. Check how the pinned Rust
engine treats a maintenance deficit in that state. Repeated observation
must never charge an already realized change twice. Reversal of hint
order must preserve the physical leg ordering and a later rejected
instruction must undo all preceding state changes in the transaction.

Use the existing two-observation layout and checked integer and record
operations. Any reduction must follow the reference's treatment of the
adverse price gap, the surviving leg and the peer's reset. Test both
fresh transactions and a combined sequence, and preserve the existing
standalone and linked dynamic-write checks. Keep the compiler free of
application-specific decisions.

## Observed transitions

The [replay](../tests/check_mixed_followup.py) extends the
[mixed refresh](MIXED_FLOWS.md) through the same tag 5 layout.
At 100% maintenance, the engine reserves the other leg's full
requirement before reducing the first live physical leg. When the
other leg alone already consumes the available principal, the first
one closes. Its opposite side enters reset and the impairment can
survive until a subsequent crank. This leaves the next position at
physical index 1. Reversing the hints does not change the target.

One history opens a long of 100,000,000 and a short of 350,000,000 at
1,000,000. The first mark rises to 1,010,000. The second mark rises
to 1,500,000 but advances only to 1,010,000 this slot. The first gain
is unsupported and is canceled by the second debit. The short receives
3,500 atoms in funding. The debit net of funding is 3,496,500. After the
original trading fees, 495,153,500 atoms of collateral remain.

| Transition | First quantity | Second quantity | Requirement | Deficit |
|---|---:|---:|---:|---:|
| Mixed refresh | 100,000,000 | −350,000,000 | 626,000,000 | 130,846,500 |
| First liquidation | 0 | −350,000,000 | 525,000,000 | 29,846,500 |
| Second liquidation | 0 | −330,102,332 | 495,153,499 | 0 |
| Two further observations | 0 | −330,102,332 | 495,153,499 | 0 |

## Arithmetic and checks

For a retained magnitude q, both the effective-price component and
the adverse gap component round up separately after division by
1,000,000. Dividing the cash available for this leg by the combined
price gives an upper bound. The [handler](../src/multi_live_finish.inc)
checks at most two decrements, then checks that the result fits and
one more atom would exceed cash. If these checks or the minimum reset
factor fail, the transaction is rejected. A partial reduction changes
the peer's basis and retains its original weight. Subsequent observations
reconstruct the already-realized flows from the original weight and
margin from the live quantity. They check the old payment ledger and
credit domains before accepting that no new reduction is required.

Ten histories cover both physical orders, both owners, current and
prior-slot marks, funding debits and receipts, and a zero-rate control.
Five require one partial reduction. Five require a full close followed
by a partial reduction of the other leg. The latter include a long and
a short entering reset. The replay reconstructs every changed account
and computes the forward margin at the retained and next quantities.
All ten histories also test a late failure after all reductions.
The pinned Rust digest for 104 commits and 25 rollbacks is
`39c4f472ee196cd92f5f603d89951fd7529910944cd87c8c7a30a08c8bb1c9ad`.
Another 90 local rejection controls check the ledger, funding revision,
leg, book and reset state independently of the receipt count.

## Limits

This lane uses the same observation slot, two authenticated marks,
100% initial and maintenance rates, zero liquidation fees and quantities
within the original profile. Both signs of funding can be present on
the partial path. Continuing after a full reset requires the original
first gain to have reached its target with a current-slot mark, with
no funding on the leg that closed. The other leg may retain an adverse
gap and prior funding. A closed book still behind its target can advance
its price again during a later observation. Its additional price and
funding reset transitions are outside this profile. The checks do not
cover later-slot repricing, independent peer settlement after a reset
or arbitrary margin schedules.

Run `python -I tests/check_mixed_followup.py build` in the
[economic environment](ECONOMIC_CYCLE.md#reproduce) for the direct
comparison. Add `--reference-only` for Rust alone or omit `build` to
check against the recorded receipt digest.
