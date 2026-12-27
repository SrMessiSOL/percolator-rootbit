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

In the historical 11-selector build, replacing explicit validation reduced the
image from 26,728 to 26,528 bytes. The figures below use one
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
checks over trailing markets. The [integrated handler](withdraw_collateral.root)
now accepts these accounts and the [position tests](POSITIONS.md) run in
the main executable. Seven accounts suffice when no position needs a
lookup.

The [earlier experiment](withdraw_no_markets.root) required exactly seven
accounts. It rejected a matching eighth account for a settled long in the
last place. Lean accepted that withdrawal because 30 free and 8 locked
covered the 38 initial margin requirement. The new handler accepts the
same case. The runner also repeats all 38 seven-account cases against the
full executable. The earlier restricted image is historical only.
