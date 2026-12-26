# Authenticated V16 time and prices

## Behavior before implementation

Use the pinned V16 wire instructions in a local VM. Pick the market slot
from the observation and time from the clock sysvar. A supplied timestamp
must never override the available clock. Reject invalid slot indices, counts,
oracle-account hints and unowned or nonwritable accounts. The target may be
a third party. Keep the fee payer distinct and compare every byte, account
metadata, fees, errors and ordered inner calls with the Rust image.

Start with one observation and an initialized manual market. Separate the
market clock, per-asset price slot, oracle freshness and funding accumulator.
Require evidence for each changed field. Use authenticated mark updates for
price movement and exercise positive, negative and zero funding wherever
the reference permits them. Keep unsupported states outside the experiment.
A late rejection must undo preceding writes. Never replace an ambiguous
runtime failure with a successful comparison.

Express the transition with the existing checked account layouts, record
views and clock primitive. Add a compiler feature only if a general need
survives a second unrelated example.

## Decision and scope

The [pinned wrapper](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs#L10450)
first accrues the hint. The engine may refresh a stale empty portfolio
and attempt another accrual with the same observation. With no protective
progress, a second funding-active step returns NonProgress. The wrapper
retains the first step. The clock can therefore be ahead of the asset.
Testing only consecutive slots would hide this distinction.

Use a separate, opt-in bundle with the real wire shapes. No compiler change
was necessary. The same runtime record views, checked signed limbs and
unsigned products express the update in all instruments.

* [ConfigureAuthMark](../src/configure_auth_mark_v16.root) (62) installs
  a mark in a live empty instrument. Read the selected oracle authority
  from its profile and require a signature. Reset its price and time
  anchors. Only slot zero has a market-wide mirror.
* [PushAuthMark](../src/push_auth_mark_v16.root) (63) updates an
  authenticated mark, target and freshness. A push cannot directly alter
  engine prices, charge funding or settle a position.
* [PermissionlessCrank](../src/crank_v16.root) (5) accepts one observation
  with no external accounts. The target portfolio is initialized, empty
  and may be unrelated to the keeper. A separate pair can hold equal
  opposite positions. Update raw and effective prices, time anchors,
  signed price and funding accumulators, epochs, the stale bit and the
  target certificate. Leave the other portfolios and all capital intact.

On an exposed asset clamp the effective move by the previous price times
the move limit times elapsed slots, divided by 10,000 and rounded down.
Limit elapsed slots to one configured segment. A new mark contributes
no funding before its publication slot reaches the prior accrual slot.
For an eligible premium, bound its absolute rate in billionths before
applying its sign. Divide the signed product of rate, elapsed slots and
effective price by one billion, rounding toward negative infinity. Apply
opposite deltas scaled by 10^15 to the long and short numerators.

This is an experiment on canonical, empty-target refresh states in live
V16 markets, with manual or authenticated marks, no pending loss,
recovery, external feeds, aggregate positive PnL or liquidation reward.
It assumes valid Rust-created state. Some unsupported combinations may
pass the local guards or return a different error. In particular this
profile cannot settle an active target, execute a liquidation, or handle
multiple hints, hybrid or EWMA oracles. Nonzero funding **accrual** here
changes market accumulators. Realization into portfolio PnL requires a
separate refresh.

The live wrapper passes zero for the resolved-close rate and does not
collect the configured maintenance fee on this path. An additional paired
control changes only bytes 112 through 127 of a funded market from zero
to 123 and cranks at slots 1 and 12. Every other observed byte, fee and
status must stay equal across rates. This check is separate from the
278-case transcript. Resolved-market closure has different fee rules.

## Reproduction

Set `ROOTBIT_HOME` to the reviewed compiler checkout and install the
pinned VM. The first command works offline from the test directory's
compressed [Rust snapshots](../tests/crank_seeds.json). The last two
regenerate each starting state in a fresh VM using the pinned Rust ELF,
check it against the tracked snapshot, and exercise the very same signed
messages. The Rust-only mode reports the digest independently of Rootbit.

~~~sh
python -I tests/check_crank.py
python -I tests/check_crank.py --artifacts build --reference-only
python -I tests/check_crank.py --artifacts build
~~~

The [comparison](../tests/check_crank.py) covers 278 observations. The
Rust-only run produced 155 successful cranks, 4 successful configurations,
43 successful pushes and 76 rejections, including atomic rollback after
two earlier instructions. It exercised capacities 1, 5, 6 and 32, a
non-signer keeper, unrelated and funded empty targets, both signs of
premium, zero rates, a newer mark, repeated clocks and skipped slots.
Every case binds the actual signed wire, slot, complete pre/post account
images, fee and exact error. These three routes have no inner calls.
Compute usage is separate. A second model checks integer arithmetic,
the updated certificate and preservation of capital and unrelated slots.

The Rust transcript digest is
`23ced1bac4f4e42c5eed039acee734317ee1e573c2e4b4cb5a99cb8fa3b66d85`.
The three-route bundle is 75,496 bytes with digest
`446a5b9e2a2cf315ef5a5e2edab8f5616effad8a2901dd1115591def2007c6a6`.
