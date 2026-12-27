# Vault payments from Lean Core

## Contract before implementation

Follow the pinned implementations of [PotPayout](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/PotPayout.lean)
and [ClaimReward](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/ClaimReward.lean).
Use one Rootbit handler for the three selectors. Require seven distinct roles
in order, DEX, market, signing authority, destination, mint, vault and classic
SPL Token. Read the selector byte followed by a little-endian u64.

| Selector | Authority offset | Balance offset | Meaning of zero |
|---|---:|---:|---|
| 9 WithdrawInsurance | 112 | 368 | reject |
| 21 ClaimReward | 80 | 400 | pay entire nonempty balance |
| 25 WithdrawBuffer | 144 | 392 | reject |

Require funded, program-owned DEX and writable market records of the exact
sizes and markers. Match the DEX in the market, then the specific nonzero
authority, mint and vault. Check destination and vault lamports. The market
status does not gate these withdrawals. Reject a zero effective payment or a
debit above the selected balance. Only then may the payment reduce that
balance. Preserve every other byte.

Invoke classic TransferChecked for the effective amount and DEX decimals.
The vault supplies **two roles** in the inner instruction, writable source
and PDA authority, with mint and writable destination between them.
Outer accounts stay distinct. The signing seeds are ASCII `dvlt`, DEX key
and the stored one-byte bump. Emit the selector, effective amount and three
zero words after the CPI succeeds. A failed CPI or subsequent instruction
must roll back ledger and token changes. Keep CPI and log traces even on
rollback.

The bound on the debit proves subtraction safe until either operand changes.
It proves neither token liquidity nor PDA authority. Keep the CPI, validation
and replay checks. A separate integer model must conserve tokens and preserve
the difference between vault balance and the debited ledger under a successful
fee-free payment. Compare signed local transactions to the pinned Core ELF.

## Implementation and evidence

[One shared handler](withdraw_pot.root) consumes the first nine data bytes.
The original ELF accepts extra data on all three selectors. One-byte and
64-byte suffixes succeed in replay. A short input or extra account fails.

The original checked CPI syntax rejected a repeated key. A first experiment
declared the vault as a PDA, validated the stored bump and used
`sign_again(vault)`. This checked the derivation twice, once in Rootbit and
once at the call. A mismatched or unusable bump returned `Custom(10)` before
invocation. The reference instead reports a runtime error.

The chosen `sign_with` form asks the runtime to check the signing derivation
at this call. The compiler requires a writable preceding role and rejects
outer signer privilege on the vault. The handler independently checks the
program-owned DEX, stored vault address, mint and beneficiary. The vault has
no authority in the caller based on this request. If the invocation fails,
Solana rolls back the prior ledger write. The assumption that the vault
enters without signer privilege excludes forged DEX states and some nested
call contexts from the comparison.

With the same compiler, replacing the earlier explicit validation reduced the
11-selector image from 26,728 to 26,528 bytes. The figures below use one
signed transaction paying ten units from each pot in isolation.

| Selector | Earlier validation CU | Call-local CU | Lean CU |
|---|---:|---:|---:|
| 9 | 3,262 | 1,734 | 2,046 |
| 21 | 3,268 | 1,740 | 2,058 |
| 25 | 3,270 | 1,742 | 2,060 |

The [additional scenarios](market_cases.py) include a distinct valid stored
bump, two classes of bad derivation for each selector, maximum debit, empty
pots, repeated and partial transfers, different recipients, wrong authorities,
missing roles, failed CPIs and rollback after earlier successes. They add
103 strict matches and [12 tracked rejection differences](MARKET.md#tracked-error-differences)
to the main comparison. All use synthetic accounts and local banks.
The [model](market_model.py) assumes initialized, classic, fee-free accounts
and representable destination balances. The [Z3 checks](invariants.py)
apply to the mathematical model under those assumptions.

## Collateral boundary

[WithdrawCollateral](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/WithdrawCollateral.lean)
additionally requires [Position](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Position.lean)
checks over trailing markets. Bound a separate experiment to exactly seven
accounts. Check the portfolio owner and DEX, all eight places and aggregate
initial margin. An active, non-flat leg in any place has no matching market in
this profile and must reject as stale. Subtract only from capital and reject
overflow in the sum of residual capital and locked maintenance margin, even
when it would mathematically cover the required initial margin. Tag 7 stays
outside full coverage until market lookup by key, freshness, settlement,
rounded margins and per-leg locks are implemented and checked separately.

The [seven-account experiment](withdraw_no_markets.root) shares a separate
11,304-byte image with initialization and collateral deposits. Its SHA-256 is
`d18c68a9ea8b0a93364e3b772887a0908dd4ef6c17d7e3dcd4a07a5e7c36ee2f`.
The [runner](check.py) separately checks 21 commits and 17 rollbacks in
that domain, including each position slot, inactive and flat sides, margin
equality, aggregate overflow, and an initialization, deposit and withdrawal
in one transaction. The exact-margin case costs 1,965 CU versus 2,343 in Lean.

An additional signed counterexample supplies a matching eighth account for
a settled long in the last slot. After the debit, 30 free and 8 locked
exactly cover 38 initial margin. The Lean binary succeeds and the restricted
profile rejects the extra account with `InvalidArgument`. The runner checks
both outcomes separately and excludes this case from the matching counts.
Rootbit needs checked lookup and typed reads of market accounts by key to
generalize this operation. Forwarding a list of accounts alone cannot
establish per-leg readiness.

Both linked images must pass the compiler's scalar load checks and the
portfolio tail-clear check. In the main image, each deposit handler has
two checked DEX reads. In the restricted image, collateral deposits have
two DEX reads and withdrawals have two looped portfolio reads. The runner
checks the expected handler, width and account for all four physical read
sites in each binary. Bounds alone do not establish margin correctness.
