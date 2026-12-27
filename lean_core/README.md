# Lean Core, portfolio lifecycle

Research prototype. No deployment or production use. This directory starts a
fresh implementation of the [Lean Core interface](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Program.lean).
Keep the Rust V16 programs and measurements as independent, frozen controls.
Do not mix the two sets of selector numbers or account layouts.

## Contract before implementation

Each call takes exactly one instruction byte. Account privileges are the
effective privileges of the transaction. None of the calls moves funds or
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

Use Python 3.13 and [the pinned Rootbit commit](https://github.com/SrMessiSOL/rootbit/commit/a246571364fdb3bf2f521a4fb5ae957ee4acb90d) from the comparison job.
Install the hashed dependencies from its `tools/security/litesvm.lock` and
`tools/security/z3.lock`. Point `ROOTBIT_HOME` at that checkout. Supply a
raw Core ELF from this exact revision. The
[certified index](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Verify/TypedCertifiedIndex.lean)
pins its size at 265,912 bytes and SHA-256 at
`02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf`.
A missing, padded or mismatched image stops the comparison.

```sh
python -I lean_core/fetch_reference.py /path/to/percolator.so
python -I lean_core/check.py --lean-elf /path/to/percolator.so
```

[The runner](check.py) compiles one Rootbit executable and validates the
linked dynamic clear at offset 72. It sends each signed transaction
unchanged to two fresh LiteSVM banks using the same program ID and slot.
[The independent model](oracle.py) predicts acceptance, failure index
and complete state. Its wind-down rule adds unbounded integers. The
Rootbit entry first establishes that the observation is in the past or
present, so subtraction cannot underflow. A u64 sum could overflow.
The direct comparison also requires the same error code, fees, return
data and absence of CPI. Synthetic keys and local balances only.

The first two-selector replay agreed on state but had 24 differing
rejection codes in 50 cases. Explicit error mappings reduced that to
eight. The general signature, initialization and surplus-account mappings
resolved the remaining cases. The two alias errors intentionally differ
between the Lean entries. Operation 5 uses 109 and operation 22 uses 1.

## Measured scope

The three-selector Rootbit executable occupies 5,408 bytes, SHA-256
`397d1aa709c5254bce1128b2a4c0cf325a9d812c57e4c15028f94bffad790227`.
The reference contains 23 selectors. Their sizes do not establish a
relative compiler advantage. The 71 signed comparisons include 12 commits
and 59 rollbacks. The following CU observations are individual fixtures.

| Operation | Rootbit CU | Lean CU |
|---|---:|---:|
| Initialize a dirty preallocated portfolio | 296 | 1,177 |
| System allocation then initialization | 446 | 1,327 |
| Start wind-down one slot beyond the limit | 301 | 388 |
| Set a matcher on an existing portfolio | 175 | 472 |
| Initialize, assign, revoke in one transaction | 646 | 2,121 |

**Open difference.** Lean emits a five-word log on each successful
operation, including earlier operations in a later reverted transaction.
Rootbit currently emits none. The runner checks this difference explicitly.
Both event work and the larger Lean dispatcher affect the CU comparison.
These cases do not establish equality for arbitrary combinations of
invalid inputs, resource exhaustion, logs or the other 20 selectors.
No Lean theorem transfers to the new code. The linked check covers one
dynamic clear. This experiment supplies no general economic proof.
