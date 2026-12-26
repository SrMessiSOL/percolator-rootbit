# V16 transfer contract audit

## C07/C08 scope and contract before execution

Use the original V16 release ELF and snapshots produced by the public
initialization, deposit, insurance, trade and resolve instructions in
LiteSVM. Run both sides with the same signed transaction, original account
layouts, recent blockhash and default budget. Retain status including
instruction index and code, fee, full account images, CPI order and
payloads. For every rejected transaction check rollback before pairing.
Compare CU only within matching outcomes. Altered input fixtures are
serialization and range tests. They are not evidence of public reachability.
This is a local functional comparison. No mainnet transactions, compiler
changes, or deployment assumptions.

The reference checks account metadata and instruction decoding before
settlement. A zero Deposit validates portfolio integrity. A zero Withdraw
skips the engine's portfolio checks. Both still validate token accounts and
portfolio identity. The transfer instructions use the same close ledger.
An active close for a position must be on the opposite side, and a
finalized ledger with quantity ADL must have no active leg for that asset.
Check positive and negative cases on both operations and both sizes
before drawing any cost conclusion. Keep all discrepancies visible.

## What changed

The contract matrix pins both [upstream source revisions](../NOTICE.md). The original ELF digest is pinned in the runner.
There are 678 comparisons. They overlap earlier suites and must stay separate
from their denominators. They are targeted controls, not a statistical sample.

| Measure | Initial C13 pair | Revised pair | Integrated |
|---|---:|---:|---:|
| Identical observations | 507 | 669 | 669 |
| Same acceptance | 574 | 670 | 670 |
| Only the candidate accepted | 87 | 0 | 0 |
| Only the original accepted | 17 | 8 | 8 |
| Both rejected with differing errors | 67 | 1 | 1 |
| Reference accepted | 266 | 266 | 266 |

All 266 successful reference transactions agree with an independent reconstruction
of all four resulting accounts. This computes sparse array compaction, capital,
vault, aggregate principal, realized losses, certificate invalidation and token
deltas directly from input bytes. It applies only to this matrix's classic SPL
balances. No successful wrapped-native or delegated-authority path is inferred.
The harness verifies the expected transfer amount and ordered keys. The equality
test compares all four accounts, exact instruction errors, ordered inner
instructions, signed bytes and fees. It excludes CU, logs and CPI stack height.
Each rejection also checks rollback of the four accounts.

### Validation map

W denotes [v16_program.rs](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs) and E denotes [v16.rs](https://github.com/aeyakovenko/percolator/blob/143e68c4917ed0400a27b952f036a5677047cd84/src/v16.rs). Numbers
refer to the pinned source revisions. The [row data](CONTRACT.csv) retain
all three candidate costs and the reference cost, including mismatches excluded from performance comparisons.

| Contract group | Original source | Rootbit check | C13 | Revised and integrated |
|---|---|---|---:|---:|
| history | W5668-5787 | both public entries | 28/28 | 28/28 |
| flags | W5679-5683, W5735-5739 | account role declarations | 20/20 | 20/20 |
| owner | W11992-12002 | owner checks, unpack fragments | 8/16 | 16/16 |
| length | W1320, W2060, W11151, W11992 | fixed token width, market prefix, portfolio growth | 16/32 | 32/32 |
| address | W11938, W12040, W12081 | authority and canonical ATA PDAs | 6/6 | 6/6 |
| cpi | W12123, W5776 | ordered signed and unsigned SPL CPIs | 4/4 | 4/4 |
| token | W11992-12120 | SplAccount, unpack_user and unpack_custody, token_checks | 40/80 | 80/80 |
| header | W702, W1371, W1424 | market_checks and market_capacity | 18/20 | 20/20 |
| portfolio | W10836, E5637, E4053 | prepare and identity | 43/44 | 44/44 |
| engine | W1371, E3245-3330 | engine_prefix and extended_config | 24/24 | 24/24 |
| wrapper | W1371 | wrapper_checks | 16/16 | 16/16 |
| shape | E6776-6876 | extended_ledger and solvency | 28/28 | 28/28 |
| clock | W4403 | prepare | 12/12 | 12/12 |
| close | E4275-4344, E4137 | receipt and active-leg relation | 36/48 | 48/48 |
| leg | E4091-4136, E16693 | views | 20/20 | 20/20 |
| receipt | E4655 | views | 16/16 | 16/16 |
| asset | E6063-6115 | referenced asset modes, lifecycle and eight signed fields | 22/88 | 88/88 |
| domain | E4147-4258, E817-838 | packed claims, lien and insurance backing | 31/40 | 40/40 |
| bounds | E6776-6876 | post-write aggregate conditions | 55/60 | 60/60 |
| equity | E16306 | signed arithmetic and settled credit bounds | 32/32 | 32/32 |
| loss | E1293, E14274, E14913 | loss settlement | 20/20 | 20/20 |
| aggregate | E4053, E14913, E15349 | stronger group and aggregate conditions in identity | 12/24 | 15/24 |

The revised entries agree on Deposit 166/169 zero and 166/169 nonzero,
Withdraw 170/170 zero and 167/170 nonzero. Each nonzero row uses seven
units. The core 654 agreed after revision. The final 24 controls stay in
the default strict run. Nine differences remain on deliberately inconsistent
synthetic states.

* When the stored market and portfolio group IDs agree with each other
  but differ from the account key, upstream accepts. Rootbit returns
  custom 16 on both deposits and on nonzero withdrawal.
* When capital exceeds the market total, upstream accepts those three
  rows. Rootbit returns custom 13. With a zero market total, the same
  stricter check rejects two deposits and precedes upstream's custom 25
  underflow on the nonzero withdrawal.

No public history producing these combinations is established. Retain
those conservative checks pending an explicit state-invariant decision.
Do not silently mark the cases equivalent. No revision changes the default
strict comparator.

### Why the original cost comparison was incomplete

The first 434 controls found 79 differences. A second 220 exposed another
76 on the partially corrected candidate. Across all 678 rows, 87 old
candidate-only acceptances concerned 53 asset decode cases, 16 token option
tags, nine domain insurance alignment cases, eight close ledger relations
and one zero-withdrawal provenance case. These are synthetic controls.
The original comparison could not establish that all validation work was
present. Replay any cost claim on the current ELF.

The generic token declaration returned fixed type errors for uninitialized
and frozen accounts, and did not expose all three COption tags. The migration
uses the ordinary packed SplAccount layout, including the native option.
Both transfers share [user](../src/unpack_user.inc) and [custody](../src/unpack_custody.inc) decoding with the insurance migration. All protocol constants and selector mappings for this trial live in the application. This still
leaves room for a reusable classic SPL unpack operation preserving validation
order. Changing the error order of existing language programs implicitly
would be unsafe.

The first revision was 170288 bytes and passed 434/434. Additional asset
and domain decoding and explicit post-state checks reached 180648 bytes,
past the previous 177544 target. A trial sharing wide modulo through native
calls increased that to 284128 bytes. A loop for three aligned insurance
fields saved only 24 bytes. The revised pair uses 176848 bytes, including
an explicit token-flow vault delta and post-loss counter check. The
1703 previous pairs still agreed on this binary. The cost of new checks
is visible on both successful and rejected paths.

### Post-state review and limits

The Rust entries revalidate the portfolio after each nonzero operation.
The migration checks referenced positions, sparse credit, provenance and
receipts before writing. Between this check and CPI, only capital, the
health flag, market totals and the negative PnL settlement counters change.
E4053-4144 does not consult capital or health. A negative PnL implies a
zero reserve before settlement. A successful withdrawal clears that loss
and leaves the reserve at zero. A nonnegative PnL remains unchanged. The
counter bound is rechecked after settlement, and the changed market shape
and external vault delta are checked before CPI. E5208-5239 constructs and
checks a token-class debit/credit proof. This port uses checked assignments
and the delta rather than constructing that Rust proof object. The host
oracle independently verifies the principal, total, custody and user deltas.
This reasoning assumes non-overlapping correct layouts and correct lowering.
It is not a formal preservation theorem.

Outstanding scope includes competing errors, all alias profiles, token
delegates and native wrapping during live CPI, very wide arithmetic error
priority, every engine configuration, large portfolios and arbitrary prior
histories. Clock rows here check a fixed slot only. The separate stale
threshold and budget matrices remain necessary. A complete Solana migration
cannot be inferred from any of these suites.

### Reproduce

Use the [integration setup](INTEGRATION.md#reproduction) to select the
Rootbit source, install the pinned Python dependency and supply the
original V16 ELF at `build/v16-sbf/percolator_prog.so`. Run from the
repository root. The [contract runner](../tests/check_v16_contract.py)
builds [Deposit](../src/deposit_v16.root) and [Withdraw](../src/withdraw_v16.root)
together by default. It checks the original ELF digest before the replay.

    python -I tests/check_v16_contract.py build
    python -I tests/check_v16_contract.py build --core

The first command returns 1 for the nine differences above and writes
`build/v16-contract-4296e729ebfe.csv`. The second command intentionally
excludes the last 24 controls, returns 0 for the initial 654 and writes
a separate file ending in `-core.csv`. A passing subset does not clear
the strict gate.

To test the same 678 rows against the full program, build the integrated
ELF and pass the path printed by the builder. These paths are for the
recorded revision.

    python -I -S tests/check_v16_integrated.py build --build-only
    python -I tests/check_v16_contract.py build --candidate build/integrated-fe241167255b/percolator_rootbit.so

The replay returns 1 and writes `build/v16-contract-fe241167255b.csv`.
Its raw report corresponds to `contract.csv` from the integrated runner.
The default comparisons test the same transactions against each ELF,
so the 678 rows must not be added to the integration count a second time.

### Historical comparison

The [combined CSV](CONTRACT.csv) also records the earlier C13 results.
That initial ELF is not part of this repository. The current source
alone can reproduce the revised pair and integrated columns. Rebuilding
all three columns requires a separately archived initial ELF with the
C13 digest below. If available, place it at `build/c13.so` and run the
following commands individually after the two complete replays above.

    python -I tests/check_v16_contract.py build --candidate build/c13.so
    python -I tests/check_v16_contract.py build --summarize build/v16-contract-86787d57c988.csv build/v16-contract-4296e729ebfe.csv build/v16-contract-fe241167255b.csv

The old replay should return 1 and report 507 matches. The summary command
checks row identity and reference outcomes, then writes `build/CONTRACT.csv`.
Compare its LF SHA256 to the archived digest. The `--candidate` option
prints the supplied candidate hash. Confirm it against the table, since
the automatic digest check applies to the original Rust ELF.

| Artifact | SHA256 |
|---|---|
| C13 pair | 86787d57c988e7e75e8e1237b9cadcbdf1937e2bb9a01ba84bdee190e0099085 |
| Revised pair | 4296e729ebfeefc404a50d61e2ab214afbb7fd841ed1ead742c10a90095ee1d4 |
| Integrated | fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f |
| Combined LF CSV | a7029b7adb1c7fd830cc330965c618524fc8a14fb5a2013496dfc25071916659 |
