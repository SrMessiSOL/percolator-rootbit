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
three withdrawals from market balances. The [position contract](POSITIONS.md)
adds collateral withdrawals, position clearing and resolved claims.
Each of the three deposits and four withdrawals performs one CPI.
A failed CPI suppresses that operation's event while retaining the
diagnostic from SPL. [Price and refresh](PRICE_REFRESH.md) add selectors
4 and 10. The [direct trade](TRADE.md) covers a subset of selector 11.
Refresh and direct trade emit no application log. Other successful entries
emit five words, matching the pinned ELF.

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

[The runner](check.py) compiles a single Rootbit executable. It validates
the [linked lookup, owned pass, read and write sites](PRICE_REFRESH.md#linked-inventory)
before sending each signed transaction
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

The 17-selector Rootbit executable occupies 125,656 bytes, SHA-256
`260d5eb2def9d400793348f3527eb0fab3c6178cd3347ad7e6ed0c986657d466`.
The runner checks the digest and reports the actual length and hash if it
changes. Compare with the exact compiler pin before updating this guard.
The reference contains all 23 selectors, so the sizes do not establish a
compiler advantage. Of 768 signed transactions, 728 match on the tested observables
including error codes (330 commits and 398 rollbacks). Another
[36 rejections](MARKET.md#tracked-error-differences) disagree on the first
error even though both restore all program and token state. The four
[unsupported trades](TRADE.md#deliberately-uncovered-cases) succeed on
Lean while Rootbit rejects them. The checker pins both groups separately. These CU
observations cover individual fixtures.

| Operation | Rootbit CU | Lean CU |
|---|---:|---:|
| Initialize a dirty preallocated portfolio | 551 | 1,177 |
| System allocation then initialization | 701 | 1,327 |
| Start wind-down one slot beyond the limit | 420 | 388 |
| Set a matcher on an existing portfolio | 440 | 472 |
| Initialize, assign, revoke in one transaction | 1,431 | 2,121 |
| Create a market in a dirty account | 997 | 770 |
| Deposit collateral | 1,638 | 1,926 |
| Deposit insurance | 1,650 | 1,931 |
| Deposit buffer | 1,660 | 1,945 |
| Withdraw insurance | 1,737 | 2,046 |
| Claim rewards, explicit amount | 1,747 | 2,058 |
| Claim all rewards | 1,750 | 2,057 |
| Withdraw buffer | 1,749 | 2,060 |
| Resolve with all beneficiary keys and no gains | 529 | 538 |
| Create and fund both market pots | 4,311 | 4,644 |
| Fund all three ledgers and resolve | 5,477 | 6,340 |
| Create, fund and withdraw both pots | 7,797 | 8,750 |
| Resolve and claim all rewards | 2,267 | 2,595 |
| Withdraw collateral at the margin limit, no open places | 2,067 | 2,343 |
| Withdraw with a settled long at place 7 | 2,718 | 2,710 |
| Withdraw with eight positions, markets in reverse order | 7,531 | 6,215 |
| Withdraw with one position and the match at record 20 | 3,288 | 3,831 |
| Clear with a gain at place 7 | 1,012 | 762 |
| Claim final gain with all beneficiary keys | 1,147 | 810 |
| Clear, resolve and claim at place 7 | 2,647 | 2,089 |
| Claim with a wide product | 1,252 | 945 |
| First price on empty market | 1,334 | 1,222 |
| Accrued funding reverses an increase | 1,598 | 1,606 |
| Refresh one market | 2,661 | 2,438 |
| Refresh eight markets twice with reversed place order | 29,668 | 29,030 |
| Direct trade opening one pair | 3,478 | 6,208 |
| Open, increase and reduce one pair | 10,896 | 17,990 |
| Open and close one pair | 6,488 | 11,802 |
| Trade, price increase, refresh both sides and trade again | 14,069 | 18,221 |

The comparison depends on the mix of operations. The 160 previously
accepted histories used 302,095 CU in this image and 309,800 in the
previous image. The reversed eight-position withdrawal fell from 8,290
to 7,531 CU. The wide claim fell from 2,151 to 1,252. Some short paths
increased, including a three-unit increase when setting a matcher,
because the linked dispatcher changed. Neither change isolates one pass.

| Successful histories | Cases | Rootbit lower | Rootbit CU | Lean CU |
|---|---:|---:|---:|---:|
| Previous sample | 160 | 98 | 302,095 | 316,261 |
| Oracle | 63 | 44 | 99,576 | 102,629 |
| Refresh, including one price update | 36 | 1 | 219,767 | 209,198 |
| Direct trade, partial domain | 65 | 65 | 251,438 | 432,392 |
| Linked price, trade and refresh | 6 | 6 | 69,079 | 85,447 |
| All accepted | 330 | 214 | 941,955 | 1,145,927 |

These totals count one signed transaction per history, including any
repeated calls. Only the wide-product refresh cost less in Rootbit. The
single-market trade result does not generalize to pending settlement or
multi-market orders. The measurements exclude rejected transactions and
VM diagnostics from the event comparison.

**16/23 selectors (69.57%) plus a partial direct trade (11).** Including
that partial route, **17/23 (73.91%)** have successful signed replays.
Six entries still lack a route. These are DEX initialization (0),
liquidation (12), takeover (15), portfolio closure (19), trade with matcher
(23) and market closure (26). Selector counts do not weight difficulty or
measure verified equivalence. The tests do not establish equality for
arbitrary invalid inputs, resource exhaustion or unsupported token layouts.
The mathematical checks cover selected model transitions. No Lean theorem
transfers to the port.
