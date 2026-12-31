# Percolator on Rootbit

## Active experimental Core port

[Reproduce the current comparison and inspect the proof boundaries](lean_core/REFERENCE.md).
The Port CLI generates all 24 operations of [Lean Core abe5eed](https://github.com/aeyakovenko/percolator-lean/tree/abe5eed176d2a18e48cf4c430c3c76d571fc74ee)
and links them into one Rootbit ELF. This includes Trade, Takeover,
TradeWithMatcher and permissionless closure of an empty bankrupt portfolio.
The reviewed profile uses zero manual handler bodies. It still requires
explicit ABI mappings and supports a subset of the LeanSVM source language.

Use **Unified Core and historical controls** for the exact build and scoped
proofs, **Pinned Lean Core reference** for the independent build and signed
comparisons, and **Lean kernel candidate with 24 selectors** for the separate
elaborated graph. The earlier 23-operation projects remain regression controls.
Formal parity and production readiness remain open.

## Frozen Lean control at 84c1302

For the following results, use [this checkout](https://github.com/SrMessiSOL/percolator-rootbit/tree/84c1302d6ece68b27dcb60697a200261ab083746).

The [integrated Core program](lean_core/INTEGRATED.md) implements all
**23 selectors** of [Lean Core revision 54c7ebe](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Program.lean)
in a single experimental Rootbit ELF. This is selector coverage within one
program. It does not establish complete semantic equivalence, coverage of
other Percolator programs or readiness for deployment.

Run [integrated.py](lean_core/integrated.py) with the pinned compiler. The
replay includes [DEX creation](lean_core/INIT_DEX.md), [takeover](lean_core/TAKEOVER.md),
[matcher CPI](lean_core/MATCHER.md), both closures and direct trading with
up to 16 market accounts and eight positions per portfolio. All 869
historical comparison cases match, including the previous 36 error
differences and three trade exclusions. Additional suites cover settlement,
fees, side cuts, mixed histories and rollback.

The [matcher scaling suite](lean_core/MATCHER_SCALE.md) varies the
number of markets and active orders independently in 760 signed v0
transactions. CI replays these, the 167 earlier matcher cases and the
84-transaction economic history against Lean and the previous Rootbit
ELF. The report labels the 17 oversized legacy fixtures separately.

The [18-selector baseline](lean_core/README.md) remains independently
reproducible. Its measurements and exclusions apply to the historical image.

## Frozen Rust V16 benchmark

The prior program, its 50-selector denominator, signed replay and
historical compiler pins remain available for regression testing.
Do not count these instructions towards Lean coverage.

The [coverage inventory](reports/COVERAGE.md) counts 9 of 50 V16 instruction
tags in the guarded profile, 12 in the position build and **31 in one
[experimental economic program](reports/ECONOMIC_CYCLE.md)**. This
counts dispatch coverage only.
The [CU policy](reports/CU_EQUIVALENCE.md) keeps eight historical differences
visible. [Local write checks](reports/WRITE_FRAMES.md) cover the standalone
handlers that change runtime-sized regions.

## Market lifecycle experiments

Run `python -I tests/check_economic.py --emit percolator-cycle.so` with
the [pinned compiler and local VM](reports/ECONOMIC_CYCLE.md#reproduce).
One image handles up to 14 simultaneous positions, revaluation and
selected liquidation with [three to fourteen marks](reports/VARIABLE_LEGS.md),
[successive liquidations with mixed gains, losses and funding](reports/MIXED_FOLLOWUP.md) on two legs,
two [authority rotations](reports/NEXT_TAGS.md), [secondary mint setup](reports/EXTRA_TAG.md),
asset shutdown, settlement, [owner-signed portfolio retirement](reports/PORTFOLIO_CLOSE.md)
and entry into recovery. The 31-tag image shrinks from 2,834,520 to
1,695,576 bytes with all 471 dynamic sites checked.
The suite matches 2,756 transactions against Rust receipts. Four
separate differences cover partial observations and same-key rotations. A
[budget sweep](reports/CYCLE_BUDGET.md) tracks 18 different outcomes across
two limits, including the two original recovery cases. The guarded default
stays unchanged.

The [frozen compiler comparison](reports/ECONOMIC_CYCLE.md#register-allocation-on-frozen-source)
uses the same 30 tags on both sides. The [loader test](reports/LOCAL_DEPLOY.md)
checks an exact-capacity local deployment, activation and signed fees.

The [keeper program](reports/OBSERVATIONS.md) dispatches zero, one and two
observations on tag 5. A mark push, [active position refresh](reports/ACTIVE.md)
and [partial or full liquidation](reports/DISTRESS.md) can run in one transaction.
Separate profiles handle single-feed Chainlink configuration and updates,
[reserve deposits and positive claims](reports/CLAIMS.md). They have different
state and account requirements. These are experimental local programs.

The [role-pair replay](reports/TRADE_ERRORS.md) distinguishes eight kinds
of repeated Trade accounts. Two other pairs still return different errors.
The [CU probes](reports/CU_BOUNDS.md) retain all eight historical mismatches
while measuring the effect of changing the signed compute limit.

[Authenticated marks and Crank](reports/CRANK.md) advance prices, market
time and funding. [Collateral and PnL checks](reports/ACCOUNTING.md)
compare a one-leg calculation against Rust, including integer rounding.
[Liquidation and settlement](reports/SETTLEMENT.md) cover a full liquidation
under the maintenance floor and principal withdrawals on resolved markets
at static prices. Each experiment has its own account and state constraints.
The guarded profile stays unchanged. All tests are offline.

## Matched position changes

The [position experiment](reports/POSITIONS.md) opens, increases, reduces,
closes and reverses paired positions in manual markets. A close releases
the leg for reuse without moving neighbors. The recorded experiments use
`--positions --rust-transfers` and
[Rootbit's checked i128 record views](https://github.com/SrMessiSOL/rootbit/blob/80dc9171bcb5b9458848ef69276fa6fd2d1fc605/scale/SIGNED_RECORDS.md).
Trading preserves bytes beyond the 9,419-byte portfolio prefix.
The original nine-route build remains the default. All profiles are offline
experiments. Prices and time stay fixed during position changes.

## Distinct-asset trading experiment

The [multi-slot report](reports/MULTISLOT.md) covers a pair of portfolios
opening positions in up to 14 distinct manual assets in one market with up to
32 allocated slots. A 1,100-byte transaction combines setup and the first
three openings. This earlier `--multislot` control still rejects a second fill
on the same asset so its original comparison can be reproduced.

## Local v4 experiment

The [behavior contract and results](reports/BEHAVIOR.md) separate the original
guarded build, a Rust-compatible transfer experiment and a restricted
[one-program first fill](reports/JOINED.md). The original guarded build
remains the default. No deployment or release.

The [runtime market experiment](reports/DYNAMIC_MARKET.md) initializes
1 through 32 allocated slots and funds two portfolios with the same program.
Its original opening trade is restricted to one slot. See the report for exact
compiler and ELF revisions, cost comparisons and outstanding differences.

[Transfer rules](reports/TRANSFER_PROFILES.md) Â· [Write checks](reports/WRITE_INVARIANTS.md) Â· [Market](reports/INIT_MARKET.md) Â· [Portfolio](reports/INIT.md) Â· [Opening trade](reports/FIRST_FILL.md)

## Original baseline

A local experiment porting selected Percolator v16 instructions to [Rootbit](https://github.com/SrMessiSOL/rootbit/tree/develop). The language and compiler live in their own repository. This project contains the application source, synthetic fixtures, replay drivers and measured differences. It has no RPC or wallet requirement. It is incomplete and unaudited. Do not deploy it or use it with funds.

## What runs

One 447,704-byte ELF handles nine of the 50 selectors in the [pinned Rust decoder](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs). The count measures interface coverage only. Upstream still creates markets, initializes portfolios and builds trade histories.

| Tag | Instruction | Checked source |
|---:|---|---|
| 3 | Deposit | [Deposit](src/deposit_v16.root) |
| 4 | Withdraw | [Withdraw](src/withdraw_v16.root) |
| 9 | TopUpInsurance | [Five accounts](src/ledger_profiles_v16.root) and [six accounts](src/ledger_topup_v16.root) |
| 37 | UpdateLiquidationFeePolicy | [Liquidation](src/policy_liquidation_v16.root) |
| 38 | ConfigurePermissionlessResolve | [Resolution](src/policy_resolve_v16.root) |
| 49 | UpdateMaintenanceFeePolicy | [Maintenance](src/policy_maintenance_v16.root) |
| 54 | SyncInsuranceLedger | [Ledger](src/ledger_sync_v16.root) |
| 58 | UpdateFeeRedirectPolicy | [Redirection](src/policy_redirect_v16.root) |
| 59 | UpdateMarketInitFeePolicy | [Initialization fee](src/policy_init_v16.root) |

The [integration driver](tests/check_v16_integrated.py) defines entry selection and ABI error mappings. Follow the [language principles](https://github.com/SrMessiSOL/rootbit/blob/6bfd0c2aa6021f15dc04c20cab7c206d64678ffb/AGENTS.md). Specify the expected observable behavior before editing source, keep the compiler frozen during a migration and move only independently justified general features into the language.

## Build locally

Use Python 3.13 with assertions enabled. From an empty parent directory, use these sibling checkouts or set ROOTBIT_HOME to the absolute path of the pinned compiler checkout.

~~~sh
git clone --branch develop https://github.com/SrMessiSOL/rootbit.git
git -C rootbit checkout --detach 6bfd0c2aa6021f15dc04c20cab7c206d64678ffb
git clone --branch develop https://github.com/SrMessiSOL/percolator-rootbit.git
cd percolator-rootbit
python -I -S tests/check_v16_integrated.py build --build-only
~~~

Expected SHA-256 of `build/integrated-fe241167255b/percolator_rootbit.so` is `fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f`. The build needs no installed third-party Python packages.

## Compare with the original

Install [the pinned runtime](requirements.txt) in a fresh environment. Follow [the reference build](reports/INTEGRATION.md#prepare-the-reference-and-local-vm) to produce `build/v16-sbf/percolator_prog.so` using the [original wrapper and engine](NOTICE.md). Keep generated keys and executable artifacts out of Git.

~~~sh
python -m pip install -r requirements.txt
python -I tests/check_v16_integrated.py build --lane mixed
python -I tests/check_v16_integrated.py build
~~~

The full comparison **exits 1** on the contract and edges lanes. Of 5,450 comparisons, 5,433 agree. Eight additional rejections and one error-priority difference occur on inconsistent synthetic states. In eight budget cases upstream aborts and the port commits. These differences matter under identical transaction budgets. The 180 mixed transactions agree, including 138 rollbacks. Some inputs repeat across lanes.

After the full run verify the 13 recorded CSVs independently. This command should exit 0 when the recorded differences, row counts, CU sums and hashes reproduce.

~~~sh
python -I -S tests/check_reports.py build/integrated-fe241167255b
~~~

## Evidence and limits

* [Integration](reports/INTEGRATION.md) describes the single ELF, failure history, shared transactions, error ordering and rollback tests.
* [Validation map](reports/CONTRACT.md) traces obligations to the Rust and Rootbit sources. The earlier candidate had 87 candidate-only acceptances on 678 controls. The current binary has zero on those controls. Budget differences are evaluated separately.
* [Equivalence at a compute limit](reports/CU_EQUIVALENCE.md) distinguishes two confirmed exhaustion errors from six ambiguous full-meter aborts. All eight remain strict differences even when a new message succeeds.
* [CU attribution](reports/ATTRIBUTION.md) separates repeated portfolio checks, iteration strategy, dispatch, arithmetic, memory operations and CPI. The 643 matched successful transfers in the historical transfer lane consume 53.19% fewer aggregate CU here. Workload composition, different algorithms and incomplete program scope prevent a general language ranking.
* [Repeated transitions](reports/HISTORIES.md) compare the integrated port, a second-pass diagnostic and original Rust. A separate host validator runs the upstream predicates on actual post-state bytes.

These experiments cannot establish full equivalence or rule out a missing validation. Expand independent histories and decide the group identity, capital and resource contracts before considering integration.
