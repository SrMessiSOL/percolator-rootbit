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

The [recipe and replay](../tests/check_economic.py) build one 2,262,296-byte
sBPF ELF with SHA-256
`0b09e867cdced500e5dec24e29cbfd726772bbc29e8b0f58d7a1d757c350e867`.
Its 33 layouts cover [28 of 50 numeric tags](COVERAGE.md). The five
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
| [Two live legs and selected liquidation](MULTI_LIVE.md) | 90 | 30 |
| [Mixed PnL and funding](MIXED_FLOWS.md) | 74 | 36 |
| [Three marked positions](MANY_LIVE.md) | 90 | 24 |
| [Reduction and reset before peer exit](PEER_EXIT.md) | 129 | 61 |
| [Forced closure and resolution barriers](RECOVERY_EXIT.md) | 92 | 72 |
| [Backing and trading fees](FEE_POLICIES.md) | 39 | 36 |
| [Owner-signed portfolio closure](PORTFOLIO_CLOSE.md) | 36 | 24 |
| Matching receipts | 1,160 | 599 |

These 1,759 matching observations include repeated setup, alternative continuations
from a common state and expected rejections. Manual setup and external
feed setup run on the same image outside their historical digest counts.
External feed bytes are independent inputs. Each table entry uses the
candidate's own state at the next step. An additional 281 historical
observations start with previously captured active-account fixtures.
Malformed local state controls run separately. A failed transaction must
leave every account unchanged except for the payer fee.

**The budget sweep tracks 18 divergent outcomes separately.** The
[266 observations](CYCLE_BUDGET.md) vary the number of open positions.
Seven differences occur at 1,400,000 CU and eleven at 1,100,000 CU.
These include both original 14-position controls. At 1,400,000 CU Rust
returns `ProgramFailedToComplete` on instruction 2. One corresponding
Rootbit transaction commits both payouts. The other rolls back at
instruction 3 with a different error. The [separate diagnostic](RECOVERY_EXIT.md)
pins both outcomes. Replaying separate transactions cannot establish
equivalence of the original atomic operation.

## Why this layout

The older dispatcher could not reach every body within a signed 16-bit
branch. Rootbit's opt-in [long dispatch and local error maps](https://github.com/SrMessiSOL/rootbit/blob/e55fcddfe35392577e120710024911772ff028b6/scale/LONG_DISPATCH.md)
preserve each handler's error meaning. The same compiler facility is
tested independently on a repair shop and an irrigation program.
Exact account counts prevent a provider ledger from becoming an unchecked
suffix. A missing external feed and an inconsistent count have distinct
errors. A valid message must match the configured number of feeds.

The first attempt at outlining split a guarded write. Rootbit now
[retains entire write intervals](https://github.com/SrMessiSOL/rootbit/blob/9bafb05173b83a7618247e382cec01f61b54783b/scale/VERIFIED_OUTLINING.md)
in each caller. The same checks verify [430 dynamic sites](WRITE_FRAMES.md)
on each linked variant. Of these, 420 words implement 284 typed assignments.
The [new pass](https://github.com/SrMessiSOL/rootbit/blob/27729072c96d06056333979b4ab5086fbafdba0d/scale/REPEATED_REGIONS.md)
also shares arithmetic repeated within one handler. The standalone
and linked verifiers recognize a [checked terminal transfer and clear](https://github.com/SrMessiSOL/rootbit/blob/27729072c96d06056333979b4ab5086fbafdba0d/scale/DYNAMIC_CLOSE.md).

| Identical routes in each comparison | Without outlining | With outlining | Reduction |
|---|---:|---:|---:|
| [Previous 21 tags](https://github.com/SrMessiSOL/percolator-rootbit/commit/3592e5bdeaa5e26564d1d2360b771ca66ebe03a8) | 2,382,360 | 1,654,216 | 30.56% |
| [Previous 27 tags](https://github.com/SrMessiSOL/percolator-rootbit/commit/cd417dfb4f10adcf539b368418c5f72ad6311c63) with original outlining | 3,178,048 | 2,233,832 | 29.71% |
| Current 28 tags with both passes | 3,445,312 | 2,262,296 | 34.34% |

All sizes are ELF bytes. The previous seven public series retained their
digests in the isolated 21-tag comparison, as did the two historical
series. Their 610 public commits cost 16,765,316 CU before sharing and
16,772,385 afterward. The pinned original Rust ELF is 1,043,672 bytes.
It implements more instruction tags and remains smaller. Applying the
new search alone to the earlier outlined 27-tag control saved 111,096
bytes at a 1.21% cost on 960 commits. On the new 28-tag source the
first pass alone yields 2,388,472 bytes. The second saves 126,176
more bytes (5.28%). New coverage increased the final size by 28,464
bytes over the earlier 27-tag artifact despite that improvement.

| Current matched workload | Without outlining (CU) | With outlining (CU) | Pinned Rust (CU) |
|---|---:|---:|---:|
| 1,160 commits | 34,098,886 | 34,583,187 | 152,023,442 |
| 599 rollbacks | 6,349,782 | 6,481,017 | 38,927,472 |

On the commits, the two passes cost 484,301 extra CU in aggregate
(1.42%). This comparison excludes historical snapshots, separate controls
and the budget sweep. It measures one fixed workload. The unshared
control SHA-256 is
`9405976ab598ee6fb4d37658dd3836c942121c4cd958535a3fbdefec12007d3b`.

The price and funding loop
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
- Two live legs can reprice together and undergo selected partial or
  full liquidation at 100% margin rates without funding or liquidation
  fees. Mixed gains and losses with signed funding are covered on the
  first two-leg refresh. A three-observation variant checks distinct
  initial and maintenance rates and selected liquidation after losses.
  Further liquidation rounds, four simultaneous marks and mixed
  three-leg refreshes remain open. The authenticated positive
  claim and market-wide debt recovery tests still use one instrument.
- After full liquidation both owners can settle in either order.
  After five partial liquidations the peer's close returns `Custom(25)`
  in Rust and Rootbit. Trying both payments atomically reverses the first.
  A signed full reduction by the debtor **before** resolution permits
  both payments and reset finalization in each of these five histories.
- A single unpaid atom can trigger recovery. Only a clock slot strictly
  after the deadline commits the transition. Resolution and withdrawal
  remain locked in mode 2. The pinned V16 engine exposes no transition
  out of that mode. A forced leg close followed by stale resolution
  exercises a different path while the market is still live.
- These tests establish finite comparisons under the selected compute
  budget. [Compute exhaustion](CU_EQUIVALENCE.md), all input combinations,
  deployment feasibility and production readiness remain separate questions.

## Reproduce

Use Python 3.13 with assertions enabled. Set `ROOTBIT_HOME` to the absolute
path of a Rootbit checkout at `27729072c96d06056333979b4ab5086fbafdba0d`.
Run from the port checkout. The export path must be new.

~~~sh
python -m pip install --no-deps --only-binary=:all: --require-hashes -r "$ROOTBIT_HOME/tools/security/litesvm.lock" -r "$ROOTBIT_HOME/tools/security/z3.lock"
python -I tests/check_economic.py --emit percolator-cycle.so
python -I tests/check_economic.py --no-outline
python -I tests/check_write_frames.py
python -I tests/check_linked_frames.py
~~~

CI uses frozen Rust digests and uploads the ELF as the
`percolator-cycle` artifact. With the [pinned original](INTEGRATION.md#prepare-the-reference-and-local-vm)
under `build/v16-sbf`, run `python -I tests/check_economic.py build`
for live differential replay or append `--reference-only` to check the
reference transcripts independently. Use `build --no-outline` for the
same live workload on the larger control. Both live runs report compute
separately from behavioral equality. The default guarded build is unchanged.
