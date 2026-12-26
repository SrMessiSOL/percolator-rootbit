# Collateral and marked profit or loss

## Contract before implementation

For matched trades without deposits, payouts or external transfers, actual
token custody must stay fixed. Both principals fund fees up to their own
capital. Aggregate principal must fall by exactly the combined charge and
insurance must rise by the same amount. Realized loss is separate from a fee.
Principal consumed by a loss must not become another user's immediately
withdrawable principal. A gain may remain a claim. A change to a market
accumulator can precede a portfolio refresh.

For a first refresh of a previously clean leg use its side, quantity and
price and funding snapshots. Recompute the signed change from the market,
including integer rounding. On a principal settlement with negative PnL
debit at most available capital. Preserve capital plus signed PnL across
this reclassification. The same interval must not be booked twice.

Use existing checked quantities and account layouts. Keep the verification
separate from the VM implementation. Prove arithmetic identities under
explicit domain assumptions and check concrete receipts against the independent
model. Exercise a mismatch in each direction. A failed transaction must roll
back everything except the payer fee.

## Proof and replay

[The model](../tests/accounting.py) asks Z3 to refute three properties over
mathematical integers. Each domain must be satisfiable. The matched pair
starts with principal A+B and insurance I in a vault of A+B+I. The two
debits are min(A, quote) and min(B, quote). Transferring these to insurance
preserves custody, even when one side cannot pay the full fee. Every
single trade step in the position comparison also checks the token account,
the exact side budgets, fee ceilings and both principals.

For a refresh with net balance N, the principal debit D is
min(A, max(0, -N)). Capital becomes A-D, signed PnL becomes N+D and
aggregate principal falls by D. This preserves A+N and never spends more
than A. The vault is unchanged. A positive claim and the assets backing
it must not be added to custody as two independent deposits.

V16 floors price and funding deltas separately. At basis 10^15 and
position scale 10^6, equal and opposite integer numerators leave zero or
one atom per component after division. Z3 proves the sum is exactly the
negative count of nonzero remainders. In the Rust replay a size of
1,000,001 and a fall from 1,000,000 to 900,000 lead to a loss of 100,001
and a gain of 100,000. Treating those amounts as exactly opposite would
reject the reference result.

The [Rootbit arithmetic kernel](../tests/settle_account.root) operates on
a projection of one active leg. [The replay](../tests/check_accounting.py)
extracts the actual basis, price and funding snapshots, current accumulators,
principal, signed PnL, paid and received funding, realized loss and aggregate
principal and positive claims. It compares the output with a separate
integer model and the [20 recorded projections](../fixtures/rust-accounting.json)
from five Rust positions, both sides and two slots. Repeating each refresh
without advancing either accumulator must not duplicate the flow. There
are also 21 model-only arithmetic cases and four rejected executions,
including a late overflow after principal changes.

With ROOTBIT_HOME pointing at the reviewed compiler, run
`python -I tests/check_accounting.py` offline. Add `build` to recreate
the observations with the pinned Rust ELF and check their exact equality.
Run `python -I tests/check_positions.py` for the full matched-trade tests.

## Limits

The proofs cover the equations under their stated premises. They do not
prove every emitted instruction implements those equations. The projection
uses checked i128 deltas and u128 products. Rust has a wider arithmetic
fallback. The projected inputs are supplied by the test, including current
market accumulators. This is not a V16 instruction or a complete refresh of
active portfolios. Risk certificates, claim attribution by source domain,
backing reservations, lock flags, ADL and bankruptcy still need separate
checks. Full account comparisons for the supported mark, liquidation and
principal settlement profiles are recorded separately.
