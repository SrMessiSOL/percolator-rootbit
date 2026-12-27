# Lean Core markets and portfolios

Research prototype. No deployment or production use. This directory starts a
fresh implementation of the [Lean Core interface](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Program.lean).
Keep the Rust V16 programs and measurements as independent, frozen controls.
Do not mix the two sets of selector numbers or account layouts.

## Contract before implementation

The three portfolio and wind-down operations below take exactly one instruction byte. Account privileges are the
effective privileges of the transaction. None of these three calls moves funds or
performs a CPI. Operations 5 and 22 each take three distinct keys. Their
portfolio belongs to the program, has lamports, is writable and occupies
exactly 904 bytes. Solana rolls back all writes if any instruction fails.
The payer still pays the transaction fee.

* **5, new portfolio.** Pass a program-owned, funded 80-byte DEX starting
  with `PDEX`, the preallocated signing portfolio and a signing owner.
  Only the first four bytes of the unused portfolio must be zero. On
  success write `PFLO`, four zero bytes, DEX key, owner key and zero the
  rest, including all eight 96-byte position records. The DEX stays intact.
* **14, start winding down.** Accept one funded, writable 456-byte market
  owned by this program with marker `MKTP` and active status. Any caller
  may set only the status byte to 1 when the last oracle slot plus the
  maximum age is strictly below the current slot in natural numbers.
  Reject equality, future observations and sums above the u64 maximum.
* **22, set matcher.** Pass an existing `PFLO` portfolio, its signing owner
  and a context. Write the third key at bytes 72 through 103, even if
  unchanged. The System program's zero key clears the matcher. Preserve
  every other byte, including reserved bytes, capital, margins and positions.

Express each operation as a checked Rootbit entry. Use direct public key
assignments and a bounded clear for the new portfolio. Reject a wrong
length before mutating the account. The signature and ownership checks
must run on each call, regardless of what an earlier instruction proved.
Compare the full resulting account state with a separate model of the
published acceptance and effect predicates. Include signed negative cases,
nonzero existing records and a later failure after successful writes.

The [market contract](MARKET.md) describes five more selectors, their data
lengths and the independent model. The [payout contract](PAYOUT.md) adds
three withdrawals from market balances. Each of the three deposits and
three payouts performs one CPI. Every successful operation emits the five words
specified by the pinned implementation. A failed CPI suppresses that
operation's event while retaining the diagnostic from SPL.

## Source anchors

The reference revision is
[`54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd`](https://github.com/aeyakovenko/percolator-lean/tree/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd).
Selectors and record dimensions come from
[Layout](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Layout.lean)
and [Records](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Records.lean).
The record predicate includes a nonzero lamport balance, as specified by
[Lean-SVM's IsRecord](https://github.com/aeyakovenko/lean-svm/blob/e7a6bbd86d6be449ee9e404d8f8128a804ef06ad/LeanSVM/Verify/PromiseWords.lean).
The data marker integers are the little-endian values of the four ASCII
bytes. A portfolio consists of a 136-byte header followed by eight legs.

| Selector | Rootbit | Lean implementation | Lean acceptance and effect |
|---|---|---|---|
| 5 | [New portfolio](new_portfolio.root) | [NewPortfolio](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/NewPortfolio.lean) | [NewPfl](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Audit/Cranks.lean) |
| 14 | [Start wind-down](start_wind_down.root) | [StartWindDown](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/StartWindDown.lean) | [WindDown](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Audit/Cranks.lean) |
| 22 | [Set matcher](set_matcher.root) | [SetMatcher](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/SetMatcher.lean) | [Matcher](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Audit/OwnerOps.lean) |

The upstream reference remains under [Apache 2.0](../LICENSE-APACHE).
The new Rootbit and Python source files are independent implementations
of the published interface under this repository's [license](../LICENSE).

## Pinned reference

The immutable public [Core program](https://explorer.solana.com/address/5wKJyhyfQg7gWXkk6s8pMCCLBAFwzXJgsDNozaDDsGcp)
is included unmodified as `fixtures/core-54c7ebe.elf` for offline replay
under the upstream [Apache 2.0 license](../LICENSE-APACHE). See the
[original authors and revision](https://github.com/aeyakovenko/percolator-lean/tree/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd).
The snapshot was read at finalized slot 486455676. The downloader checks
the upgradeable loader, data address, immutability, zero padding, exact
length and digest. It never signs or sends a transaction. The replay itself
requires the certified length and digest even for an external file.
CI uses only the local snapshot and empty LiteSVM banks for execution.

## Local differential replay

Use Python 3.13 and the exact compiler revision in the [lean-core job](../.github/workflows/develop.yml).
Install the hashed dependencies from its `tools/security/litesvm.lock` and
`tools/security/z3.lock`. Point `ROOTBIT_HOME` at that checkout. Supply a
raw Core ELF from this exact revision. The
[certified index](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Verify/TypedCertifiedIndex.lean)
pins its size at 265,912 bytes and SHA-256 at
`02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf`.
A missing, padded or mismatched image stops the comparison.

```sh
python -I lean_core/check.py --lean-elf lean_core/fixtures/core-54c7ebe.elf
```

To read a separate public copy, run `python -I lean_core/fetch_reference.py /path/to/percolator.so` and pass it to the same checker.

[The runner](check.py) compiles the main Rootbit executable and a separate
restricted profile. It validates the linked dynamic clear at offset 72 in
each image. It sends each signed transaction
unchanged to two fresh LiteSVM banks using the same program ID and slot.
[The independent model](oracle.py) predicts acceptance, failure index
and complete state. Its wind-down rule adds unbounded integers. The
Rootbit entry first establishes that the observation is in the past or
present, so subtraction cannot underflow. A u64 sum could overflow.
The direct comparison also requires the same error code, fees, return
data, application logs and inner transfers. Synthetic keys and local balances only.

The first two-selector replay agreed on state but had 24 differing
rejection codes in 50 cases. Explicit error mappings reduced that to
eight. The general signature, initialization and surplus-account mappings
resolved the remaining cases. The two alias errors intentionally differ
between the Lean entries. Operation 5 uses 109 and operation 22 uses 1.

## Measured scope

The 11-selector Rootbit executable occupies 26,528 bytes, SHA-256
`f9baa0f653242f1dd14ab596b7f984de8dda1d8c823435cb6643990d8d76d258`.
The runner checks the digest and reports the actual length and hash if it
changes. Compare with the exact compiler pin before updating this guard.
The reference contains all 23 selectors, so the sizes do not establish a
compiler advantage. Of 332 signed transactions, 304 match on the tested observables
including error codes (78 commits and 226 rollbacks). The remaining
[28 rejections](MARKET.md#tracked-error-differences) disagree on the first
error even though both restore all state. The checker pins those differences
separately. These CU observations cover individual fixtures.

| Operation | Rootbit CU | Lean CU |
|---|---:|---:|
| Initialize a dirty preallocated portfolio | 550 | 1,177 |
| System allocation then initialization | 700 | 1,327 |
| Start wind-down one slot beyond the limit | 415 | 388 |
| Set a matcher on an existing portfolio | 434 | 472 |
| Initialize, assign, revoke in one transaction | 1,418 | 2,121 |
| Create a market in a dirty account | 997 | 770 |
| Deposit collateral | 1,637 | 1,926 |
| Deposit insurance | 1,648 | 1,931 |
| Deposit buffer | 1,654 | 1,945 |
| Withdraw insurance | 1,734 | 2,046 |
| Claim rewards, explicit amount | 1,740 | 2,058 |
| Claim all rewards | 1,743 | 2,057 |
| Withdraw buffer | 1,742 | 2,060 |
| Resolve with all beneficiary keys and no gains | 524 | 538 |
| Create and fund both market pots | 4,303 | 4,644 |
| Fund all three ledgers and resolve | 5,463 | 6,340 |
| Create, fund and withdraw both pots | 7,779 | 8,750 |
| Resolve and claim all rewards | 2,255 | 2,595 |

Relative to the three-selector pilot, this sample adds a larger dispatcher
and event logging, including the clock read for portfolio operations.
Wind-down and market creation cost more than Lean in these examples.
Some resolution paths also cost more. The earlier event gap is closed on
the tested histories, including earlier successful calls in reverted
transactions. VM diagnostics such as compute counters remain outside the
event comparison.

The tests do not establish equality for arbitrary invalid inputs, resource
exhaustion, unsupported token layouts or the remaining 12 selectors.
The [separate collateral profile](PAYOUT.md#collateral-boundary) demonstrates
one accepted Lean withdrawal outside its supported domain. The
linked check addresses the portfolio tail clear. The mathematical checks
cover selected model transitions. No Lean theorem transfers to the port.
