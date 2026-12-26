# Manual V16 settlement

## Contract before implementation

Resolve a live market at the current slot with the live market authority.
Reject reversed time, wrong authority, missing signature and repeat
resolution. Change only the mode, current slot, resolution slot and stale
loss flag. Keep the header length and every price record intact.

In an already resolved market with unchanged marks, zero funding, no
maintenance charge and no entitlement or loss outstanding, detach each
portfolio's legs from its side of the book. Preserve opposite exposure
until its own settlement. Remove the detached side's quantity, weight,
position count and blocker. Invalidate the health certificate and clear
the active bitmap. Transfer the portfolio capital from custody to its
owner's token account. Subtract that payout exactly once from the vault
and aggregate principal. Insurance is untouched. Another close can never
pay it twice. Reject bad provenance, destination and custody. A transaction
with a successful payout followed by an error must restore all balances
except the transaction fee.

Use the existing ABI for ResolveMarket (19) and CloseResolved (30).
Account data, signer checks, indexed record views and token CPI are
ordinary checked language operations. Keep this profile opt-in. Check
both closing orders, both signs, multiple assets and a flat account,
with exact signed messages and complete account images against the
pinned Rust implementation.

## Liquidation is a different transition

The pinned decoder has no separate liquidation tag. PermissionlessCrank
(5) selects liquidation from live risk and oracle state. Charging a fee,
resolving a market and closing a resolved portfolio do not by themselves
exercise liquidation. Test that branch separately.

## Design and observed decisions

[ResolveMarket](../src/resolve_market_v16.root) and
[CloseResolved](../src/close_resolved_v16.root) use the two and seven
account forms of the wrapper. The observed mode transition sets the
current and resolved slots, leaving the asset books and last accrual
slot alone. The resolved wrapper ignores the legacy fee argument. The
market's maintenance rate is authoritative and this profile requires it
to be zero. The owner key must match even when a signature is optional.
The principal transfer uses the canonical vault, mint and token program.
The wallet destination must be initialized, owned by the portfolio
owner and free of delegate and close-authority rights.

The [settlement tests](../tests/check_settlement.py) exercise 70 signed
transactions across five manual markets, including both signs, one and
several assets, both closing orders, permissionless calls, repeated
payout requests, premature closure, authority and destination errors and
atomic rollback after a token transfer. There are 45 commits and 25
rollbacks. Replaying a closed portfolio in the seven-account form
performs no CPI. No rent or ownership change to the portfolio is implied.
The check is for valid manual books without pending losses, funding,
source claims, liens, accrued fees or positive PnL. It cannot authorize
haircuts, bankruptcy, partial progress, multi-stage receipts or the
three-account form of a zero payout. The current synthetic cases use
zero force-close delay. The direct signer check for a nonzero delay is
outside this transcript.

The [liquidation handler](../src/liquidate_v16.root) covers the no-hint
selection of the full-close action on one freshly certified losing leg.
It checks the supplied deficit and independently computes the maintenance
requirement. If equity is below the absolute maintenance floor, reducing
to any nonzero position would still violate maintenance. The engine must
close the whole position in this domain. A full close zeroes effective
interest and both weights, clears the target leg and resets the opposite
side's accumulator into its final value. The counterparty's stored count
survives until its own refresh. Fees debit principal and credit insurance
and the two domain budgets without moving any tokens.

The [liquidation tests](../tests/check_liquidation.py) start from six
[snapshots](../tests/liquidation_states.json) immediately before that
action. The live check regenerates every account through the pinned Rust
program using market setup, authority mark configuration, a trade, a
price push, and a first crank with an observation. This previous crank
settles the loss against capital. The comparison concerns the **second**
crank. The snapshots contain only synthetic account states. Each row is a
base64-encoded zlib stream of a JSON list of serialized accounts in
`initialization_vm.address_data(1)` order.

The first refresh deducts 125,000,000 after an initial 750,000 trading
fee from 500,000,000 capital. The remaining 374,250,000 falls 750,000
below the 375,000,000 maintenance floor. The tests exercise both the
long at a 500,000 mark and the short at a 1,500,000 mark. With a 25 bps
liquidation rate the additional debit is 312,500 and 937,500 respectively.
Separate cases use a zero fee or a cap of 77,777. The original and an
unrelated caller both trigger the same economic result, with no keeper
reward. A read-only target and an invalid instruction after liquidation
both roll back. These are 12 commits and 12 rollbacks.

In these snapshots the target alone has crystallized a loss and has
spent none of it. Custody equals aggregate principal plus insurance plus
this loss before and after the fee transfer. The program checks the
market's vault field against those terms. The harness also checks the
actual SPL balance. Moving the crystallized counter up or down by one
atom in each input yields 12 additional candidate-only rollbacks. This
restriction would exclude other valid histories with several loss
contributors or prior consumption. These controls stay outside the
unchanged Rust comparison.

This separate three-account experiment assumes one market slot, one
matched pair, a current authenticated mark, no funding, no fee debt,
no pending recovery and an affordable charge. It is not a general crank
dispatcher. Healthy accounts, partial liquidations, multiple legs,
rewarded keepers, socialized losses and recovery are outside this
route. No new liquidation tag was added. The arithmetic, checked views
and CPI needed no compiler changes.

## Reproduction

Set `ROOTBIT_HOME` to the pinned Rootbit checkout. The first two commands
replay offline. The last two also compare every observation against the
[pinned Rust build](INTEGRATION.md). Append `--reference-only` to a live
command to print the Rust-only transcript digest.

~~~sh
python -I tests/check_settlement.py
python -I tests/check_liquidation.py
python -I tests/check_settlement.py build
python -I tests/check_liquidation.py build
~~~

Both suites bind the transaction bytes, snapshot, slot, all resulting
accounts, fee, exact error and ordered inner calls. Each failed transaction
must restore all accounts except the payer's fee. Physical account changes
and collateral are also checked by an independent model. Compute usage is
separate from these observations under the [CU policy](CU_EQUIVALENCE.md).
The two test bundles are independent experimental images. Neither changes
the default routes.

## One executable from initialization to payout

The [lifecycle build](../tests/check_lifecycle.py) also links the two
settlement handlers into the existing position recipe. It places the
longest body last to keep selector branches in reach. This image has
14 distinct tags. It uses one ELF for initialization, deposits, trading,
resolution and both payouts. The 70 settlement observations must match
the same digest as the isolated pair. The live comparison also checks
the preparation transactions against Rust. Replaying an existing
observation with a second image does not increase the case count.

Run `python -I tests/check_lifecycle.py` offline or append `build` for
the direct comparison. The one-hint crank and the zero-hint liquidation
use different wire lengths and state premises. They remain separate
experiments and do not participate in this static-price settlement chain.
