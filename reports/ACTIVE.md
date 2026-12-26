# Active portfolio refresh

## Intended behavior

A permissionless caller supplies a market and a single-leg portfolio.
Read the clock, price and funding accumulators from the program's own state.
Use the ordinary V16 mark and Crank instructions. Preserve all balances
outside those two accounts. Do not transfer any tokens or require the
portfolio owner's signature.

Accrue exactly one segment. Compute the difference between the new and
stored price and funding snapshots separately, rounding each signed flow
toward negative infinity. A loss consumes the target's capital and creates
fresh counterparty backing in the target's domain. A gain increases the
opposite domain's claim. Only the fraction supported by available backing
may enter certified equity. Recompute margin with any adverse target lag.
Repeating the same accumulators must leave capital, PnL and counters
unchanged even when the counterparty has refreshed in between.

Start with a single unmodified pair, no liens or debt, fresh backing and
one direction of price movement. Reject unsupported transitions including
net loss against a prior positive claim, stale backing and social loss.
A rejected later instruction must undo earlier writes.
Compare full states against the pinned Rust ELF and retain a deterministic
offline replay. Keep the empty-portfolio control unchanged.

Use existing Rootbit record views, checked signed arithmetic and typed
writes. The independent sensor program in Rootbit already exercises the
same signed-field lowering. This experiment needs no compiler special case.

## Observations and decisions

The [Rust reference](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs)
can commit a new maintenance deficit on the first Crank. Requiring the
account to remain healthy after realizing a loss would prevent the next
Crank from selecting liquidation. The [new handler](../src/active_crank_v16.root)
therefore accepts healthy inputs, records a deficit on a fresh principal
loss and leaves the position open. Six histories land on exactly the
previously recorded [liquidation inputs](../tests/liquidation_states.json),
including the payer balance and certified deficit.

With only one unencumbered domain, the credit rate is the floor of
`backing * 10^12 / face`, capped at 10^12 and set to the cap when
face is zero. Certified equity adds the floor of `pnl * rate / 10^12`
to capital. In one path a face value of 20,099 atoms supported by 10,000
atoms initially contributes only 9,999. The next refresh observes the
counterparty's new backing. A certificate may change even if both price
and funding deltas are zero. A regression checks that principal, claims
and counters remain unchanged on that refresh.

The initial straight translation exceeded the compiler's 32,000 instruction
limit without optimization. Computing each scaled aggregate once in the
source and reusing it in both the header and the domain kept the unoptimized
build within the limit. Both standalone modes cover 38 dynamic word stores
in 24 record assignments. The three-route image has 53 such words. The
frame checks apply to individual writes, while complete conservation and
certificate checks apply to the committed result.

## Evidence and limits

Use the reviewed compiler through `ROOTBIT_HOME`. Run the first command
offline. The last two use the pinned Rust ELF to regenerate the inputs.

~~~sh
python -I tests/check_active.py
python -I tests/check_active.py build --reference-only
python -I tests/check_active.py build
~~~

The [comparison](../tests/check_active.py) binds the signed message,
slot, full account images, transaction fees, error and inner calls.
159 commits include nine mark pushes, 144 refreshes with both orderings
of the two portfolios and six transitions into deficit. Eighteen rollbacks
include a later invalid observation after a successful push and refresh.
Another 104 commits cover fractional gains, repeat refreshes and active
instruments 1, 2 and 13. The digest is
`451427e1c5968b56d495f11a41fb01d7f08c5c134d0701af9d93cbc6b44a5d3b`.
Nine modified-state guard tests and three malformed observation counts
are separate from these Rust cases. The
same image reruns the original 278 mark and empty-target observations.
The first 177 cases have transcript hash
`d6f2c4ac6d169e6f394018e17aaf953369c7608d2b5849ce257ff2ae9fc8916a`.
The 226,696-byte image hash is
`9366628a83afdb8c25abe942ff657d10f6ff514126308101489aa101c97079e4`.

Two counterexamples changed the guards. For 456,789 units and a one-tick
move, the winner earns zero while the loser has already backed one atom.
The winner can refresh only when this backing belongs to the opposite
domain. A test swaps the domain records without changing the aggregate
and checks rollback. On a nonzero instrument, deposited insurance can
remain on instrument zero while trading fees accumulate on the chosen
instrument. Sum all configured budgets with a bound of 14 and reject a
one-atom change on another instrument.

In the combined Crank replay, eight more histories start with a live
position and submit an authenticated push, active refresh and zero-hint
Crank in one transaction. The first two instructions also run as separate
transactions and must reproduce the recorded [distress inputs](../tests/distress_states.json).
These include a healthy pair, two full exits and five partial exits.
The 24-observation digest is
`3b628340aee825203230c6d33b146d78b5eb9acf28750bc2ab0b4407511a6631`.

This covers one active leg in portfolio slot zero on an authenticated
instrument, one paired position, no ADL and a single fresh backing bucket.
The observations use market instruments 0, 1, 2 and 13 with one or several
configured instruments. The other instruments remain unchanged. Gains and losses on
an already encumbered claim, sign changes, rolling expired buckets,
several simultaneous source domains, repeated mark pushes after a new risk
epoch, previously distressed targets, unpaid debt and disbursements are
outside this profile. Assume valid Rust-created inputs. Checked 128-bit
products can reject values supported by Rust's wider fallback. Compute
budget equality, arbitrary inputs and economic safety are unproven.
