# Lean Core market rules and capital accounting

The comparison totals and error differences below describe `check.py`.
See the [current integrated results](INTEGRATED.md) for the new ELF.

## Contract before implementation

Obtain the exact instruction layouts, error order, account rights and events
from the pinned Lean Core revision. Compare signed transactions against its
unmodified ELF and an independent model using mathematical integers.

* CreateMarket (2) accepts a funded, unused 456-byte signing account and
  the correct quote mint. Validate the full margin, fee, funding, beneficiary
  and price-move constraints. Increment the 80-byte DEX's positive serial
  exactly once and copy the old serial into the new market. Clear every stale
  byte. No initial open interest, gains, collateral or monetary pools.
* ResolveMarket (16) requires a winding-down market with zero open interest,
  raw basis and active legs. Freeze the payout ratio at min(pool, gains) over
  gains. With outstanding gains, preserve all balances. With none, distribute
  unclaimed balances to their eligible destinations. In either case preserve
  pool + insurance + buffer + rewards as an integer and reject overflow.
* Deposits (6, 8, 24) must use the quote mint and vault of the selected DEX
  and a signed transfer through classic SPL Token. Increase one matching
  ledger by exactly the vault increase and source decrease. The insurance
  and buffer pots accept active and winding-down markets only. Reject zero,
  overflow and any failure from SPL. Restore all state on failure.
* Include the exact ordered five-word log from each completed call, including
  when a later instruction fails. Check the error index, every account byte,
  fees, return data and all SPL instructions. Do not transfer any theorem or
  production claim from Lean to the new sources.

The intended Rootbit spelling uses typed account fields, checked arithmetic,
`invoke` with a pinned target and an explicit `log64` operation. Test
boundary values, invalid records, different beneficiaries, multi-call
histories, rollback and conserved totals, independently of compiler output.

## Source and wire contracts

Read the [records](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Records.lean)
at the same revision as the [replayed image](README.md#pinned-reference).

| Tag | Rootbit | Lean | Input bytes | Roles |
|---|---|---|---:|---|
| 2 | [Market creation](create_market.root) | [CreateMarket](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/CreateMarket.lean) | 209 | DEX, market, mint, oracle |
| 6 | [Collateral](deposit_collateral.root) | [Deposit](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Deposit.lean) | >= 9 | DEX, portfolio, payer, source, mint, vault, SPL |
| 8, 24 | [Insurance, buffer](deposit_pot.root) | [Deposit](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Deposit.lean) | >= 9 | DEX, market, payer, source, mint, vault, SPL |
| 16 | [Resolution](resolve_market.root) | [Resolve](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Resolve.lean) and [HandOn](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/HandOn.lean) | 1 | Market |

The two pot deposits share a handler. Fees and limits use integer arithmetic.
Creation stages recipient keys in the owned market before testing all 32 bytes
for zero. The new keys stay invisible outside the invocation until validation
succeeds. Negative cases check that late rejection restores the original dirty
bytes and DEX serial. The deposit handler updates its selected ledger before
invoking SPL Token. A failed transfer must abort the transaction and emit no
success event. The runner retains logs and inner instructions from earlier
successful calls even if a later call fails.

## What changed during the experiment

The earlier compiler could not emit the five-word application events. The
new terminal `log64` operation allows a deposit event after a successful
CPI using only the original instruction fields and constants. The event uses
the requested amount in its second word. Market and portfolio events use
the clock slot instead. The first deposit build returned invalid account
data when both the DEX owner and length were wrong. Checking the owner before
the explicit 80-byte DEX length restored the reference error in those cases.
Overflow cases require the Solana arithmetic overflow status rather than an
application-defined code. Retain the explicit ledger and serial checks because
the error is observable.

The next review found that the oracle account must also be distinct
from the DEX, market and mint. All three alias cases now agree on
`Custom(109)`. The deposit handlers in the pinned Core accept trailing
instruction data. A uniform exact-length dispatcher rejected valid payments.
The two deposit handlers now permit extra bytes after the nine-byte prefix.
Tests cover one and 64 extra bytes on each route, as well as short data.
The [three payouts](PAYOUT.md) accept the same suffixes.
The other five selectors still require their exact lengths. The pinned
SPL target now returns `IncorrectProgramId` on substitution. Absent transfer
sources and vaults return `AccountNotRentExempt` through the explicit
lamports check.

## Tracked error differences

The [runner](check.py) has 830 strict matches, three [unsupported
trades](TRADE.md#deliberately-uncovered-cases) and a distinct set of
36 rejected transactions. All 36 check the exact error on each side,
instruction index, account rollback, fees, return data, application logs
and empty CPI transfers. A changed status makes the run fail.

| Cases | Conditions | Rootbit | Lean Core |
|---|---|---|---|
| 14 | Each deposit and payout, once with a read-only user token account and once with a read-only vault | `Custom(4)` | `PrivilegeEscalation` |
| 22 | Absent fixed record. DEX or target at market or portfolio creation or any payout, market at wind-down or resolution, portfolio at matcher selection, target ledger on each deposit, or either record at clear or claim | `InvalidAccountData` | `IllegalOwner` |

Rootbit checks writable privileges before forwarding the CPI. Preserve this
guard even though Lean reaches the runtime privilege check. In the second
set the runtime presents an absent record as empty and system-owned.
Rootbit's fixed layout checks size first, while Lean checks ownership first.
These observations do not settle precedence for other malformed combinations.

## Economic checks and limits

[The independent model](market_model.py) builds full records from bytes and
uses unbounded arithmetic to calculate balances. [The replay](check.py)
checks the ordered inner instruction accounts, payload, stack height,
program, outer index, account results, payer fee, errors and application logs.
[The scenarios](market_cases.py) include all eight beneficiary combinations,
present and exhausted gains, every open-interest guard, exact fee and step
thresholds, rejected overflows, repeated deposits, the last representable
balance, an insufficient token balance after an earlier successful deposit,
and a rejected deposit after a successful resolution. Some tests use
synthetic boundary states that need not arise from a funded DEX.

[The model obligations](invariants.py) check that each set of assumptions is
satisfiable before using Z3 to rule out a counterexample. For distinct
classical token accounts, assume a successful fee-free transfer and a
representable credit. The vault increase must equal the ledger increase,
and the source plus vault sum must remain unchanged. For the eight key
configurations, the sum of the four resolution balances is conserved and
the payout numerator never exceeds the denominator or the pool. When gains
remain, the four balances stay untouched. The market calculation also
checks all 1,500 permitted price steps at the largest admitted fee, since
each fee term is monotone. These properties apply to the model. Differential
execution checks the actual binaries on the named cases.

The fixtures cover initialized classical SPL Token accounts and
insufficient-funds failures. They do not model all token authorities,
extensions or error combinations. [Payouts](PAYOUT.md) exercise a vault
that acts as both source and signer. [Collateral withdrawal](POSITIONS.md)
now checks each open position against a variable list of markets.
