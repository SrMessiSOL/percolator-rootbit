# A single V16 economic program

## Contract before linking

Use one unchanged program image and one program ID from empty market
and portfolio accounts through the last instruction of each history.
Take all state transitions from that program. Compare the pinned Rust
program in a separate bank at every step, with the same signed bytes,
complete account images, error and index, fees and ordered inner calls.
Record computation separately. Recreating a bank with its previous
account vector is permitted. Substituting a reference portfolio, injecting
a pending close ledger or rewriting an intermediate balance is forbidden.

Exercise simultaneous positions and position changes. Cover authenticated
marks, signed profit and loss, partial and full liquidation, reserve-backed
positive payments, an asset shutdown and a market with a residual close.
If a single chunk leaves a debt, first check normal liquidation rollback.
Use public instructions to reach any outstanding ledger before crossing
its authenticated deadline. A recovery lock must prevent a payout if
Rust prevents one. Require a later error to undo preceding writes and
token movements within the same transaction.

Only the portion of a loss covered by the account can increase reserves.
An uncovered loss stays signed on the ledger and certificate. Negative
equity must never be cast to unsigned principal. Check conservation of
the token vault, physical backing and the other portfolio. Preserve
all historical profiles and continue to check their original digests.

## Results

The [recipe and replay](../tests/check_economic.py) build one 2,382,360-byte
sBPF ELF with SHA-256
`1eb38cc3954bef9208574ff385d2ed3c5e5e1e0d4f23a47cdd4d898b7c6a7a2a`.
Its 25 layouts cover [21 of 50 numeric tags](COVERAGE.md). The four
Crank layouts and both insurance account lists share selectors.

| Replay on this image | Committed | Reverted |
|---|---:|---:|
| [Mixed books and position changes](CYCLE_TRADE.md) | 108 | 14 |
| Reduction to one active position and signed PnL | 76 | 4 |
| [Reserve-backed payouts](CYCLE_CLOSE.md) | 102 | 24 |
| Liquidation and attempted exits | 138 | 18 |
| [Asset and market recovery](CYCLE_RECOVERY.md) | 95 | 85 |
| Manual settlement | 45 | 25 |
| External feed and observation pairs | 46 | 146 |
| Total | 610 | 316 |

These 926 observations include repeated setup, alternative continuations
from a common state and expected rejections. Manual setup and external
feed setup run on the same image outside their historical digest counts.
External feed bytes are independent inputs. Each table entry uses the
candidate's own state at the next step. An additional 281 historical
observations start with previously captured active-account fixtures.
Malformed local state controls run separately. A failed transaction must
leave every account unchanged except for the payer fee.

## Why this layout

The older dispatcher could not reach every body within a signed 16-bit
branch. Rootbit's opt-in [long dispatch and local error maps](https://github.com/SrMessiSOL/rootbit/blob/e55fcddfe35392577e120710024911772ff028b6/scale/LONG_DISPATCH.md)
preserve each handler's error meaning. The same compiler facility is
tested independently on a repair shop and an irrigation program.
Exact account counts prevent a provider ledger from becoming an unchecked
suffix. A missing external feed and an inconsistent count have distinct
errors. A valid message must match the configured number of feeds.

Outlining produced a smaller working candidate but split a guarded
write. We disabled it for this image and verified [237 physical write
sites](WRITE_FRAMES.md) on the same linked bytes as the replay. Of these,
228 words implement 162 typed assignments. The price and funding loop
uses two iterations and rounds each signed component separately. This
keeps the plain handler below 32,000 slots without changing the limit.

An uncovered debit reduces principal to zero. Only paid principal
increases backing. The remaining debt appears as negative PnL and equity,
an exact deficit and a lock. A deposit in a different domain cannot
increase this side's support rate. A local test swaps two credit records
while preserving aggregate backing. An early implementation accepted
this after a rounded zero credit. The guard now rejects it. Misaligned
backing is rejected at mark publication before refreshing the position.

## Boundaries

- Trading reaches 14 simultaneous positions in a 32-slot allocation.
  Four histories reduce three or fourteen positions to one, reprice
  the first or last instrument and realize both sides. A separate
  three-position history shuts down one asset, detaches both owners'
  selected legs, resolves the market and pays both owners.
- Authenticated positive claims, liquidation and market-wide debt
  recovery use one instrument. General cross-margin liquidation and
  simultaneous repricing of several live legs remain open.
- After full liquidation both owners can settle in either order.
  After five partial liquidations the peer's close returns `Custom(25)`
  in Rust and Rootbit. Trying both payments atomically reverses the first.
- A single unpaid atom can trigger recovery. Only a clock slot strictly
  after the deadline commits the transition. Resolution and withdrawal
  remain locked in these cases. Exit from market recovery is unverified.
- These tests establish finite comparisons under the selected compute
  budget. [Compute exhaustion](CU_EQUIVALENCE.md), all input combinations,
  deployment feasibility and production readiness remain separate questions.

## Reproduce

Use Python 3.13 with assertions enabled. Set `ROOTBIT_HOME` to the absolute
path of a Rootbit checkout at `e55fcddfe35392577e120710024911772ff028b6`.
Run from the port checkout. The export path must be new.

~~~sh
python -m pip install --no-deps --only-binary=:all: --require-hashes -r "$ROOTBIT_HOME/tools/security/litesvm.lock" -r "$ROOTBIT_HOME/tools/security/z3.lock"
python -I tests/check_economic.py --emit percolator-cycle.so
python -I tests/check_write_frames.py
python -I tests/check_linked_frames.py
~~~

CI uses frozen Rust digests and uploads the ELF as the
`percolator-cycle` artifact. With the [pinned original](INTEGRATION.md#prepare-the-reference-and-local-vm)
under `build/v16-sbf`, run `python -I tests/check_economic.py build`
for live differential replay or append `--reference-only` to check the
reference transcripts independently. The default guarded build is unchanged.
