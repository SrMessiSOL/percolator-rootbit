# V16 settlement with positive source claims

## Contract before implementation

Run the existing seven-account CloseResolved instruction after one
authenticated mark change has been realized on both portfolios and
the market has resolved. In a one-slot book with no funding, fees due,
prior liens or stale obligations, the winning side holds a single claim
on the opposite domain. Require fresh unencumbered backing at full rate.

Detach the supplied leg only. When the winner closes first, keep both
principal and PnL in place until the other side has detached. The loser
receives only remaining capital. Once all blockers are gone, consume
exactly the winner's claim from the corresponding reserve, record the
provider receivable, pay capital plus realized profit, and retire the
claim. A replay must never move more tokens. Reconcile physical custody
with principal, insurance and unconsumed backing before and after every
payout, including any extra provider deposit and sub-atom rounding of
the trade. Preserve the other reserve. A later failure must undo earlier
payouts in the transaction.

Use ordinary checked integers and typed records for the market, leg,
sparse source claim and reserve. Preserve the original Rust instruction
encoding, ordered accounts and SPL transfer. Keep this experiment separate
from the existing static-price settlement route and compare both closing
orders against the pinned Rust ELF before treating any case as covered.

## Backing deposit contract

Support the five-account TopUpBackingBucket (24) instruction on a live
active single-slot market before a claim exists. The configured reserve
authority can fund either empty or fresh domain. Further deposits must
keep the same expiry. Scale only internal backing, leave insurance and
capital unchanged and transfer the matching unscaled SPL amount. Reject
expired deposits, a changed expiry, insufficient funds, bad credentials,
and any extra account that might require an accompanying provider ledger.
The zero amount path must leave all state unchanged, without CPI.

## Observed behavior

The losing portfolio's refresh crystallizes a principal loss into
fresh backing, even if nobody made an explicit deposit. Rust rounds
the positive change down and the magnitude of the loss up. With a
1,000,001-unit long and a mark falling from 1,000,000 to 900,000,
the loss is 100,001 and the gain is 100,000. The remaining atom stays
in the reserve. A provider deposit of 200,000 in that same domain
leaves 200,001 after payout. A deposit in the other domain stays
untouched.

The market freezes the slot at resolution. The reference still consumes
fresh backing when the caller arrives after expiry in real time if the
bucket was fresh at that frozen slot. Tests wait until slot 51 for this
case. The book's risk epoch and the consumed domain's credit epoch each
advance twice on conversion. A depleted reserve becomes consumed. With
a surplus it remains fresh. The consumed amount and the provider
receivable are recorded in units of 10^12 per collateral atom.

[Reserve deposits](../src/claim_reserve_v16.root) and
[positive settlement](../src/claim_v16.root) share one opt-in image.
An early draft reused a deposit include whose selector check was tied to
insurance. The first live replay rejected every backing deposit. The
new route keeps the existing PDA derivations and checks selector 24
explicitly. Both programs use fixed-size record regions, with two
domains in the single asset slot. Neither emits a dynamic tail store.

## Evidence and scope

[The regression](../tests/check_claims.py) starts from six pairs of
[full account snapshots](../tests/claim_states.json) taken after
trading and at resolution. The live command rebuilds both snapshots
with the pinned Rust ELF, including the provider transaction, mark
push, two refreshes and resolution. It compares all signed messages,
fees, exact errors, inner calls and account bytes. The offline replay
checks the same frozen digest. The snapshots use the compressed format
of [the liquidation tests](../tests/check_liquidation.py).

There are 126 reference observations. The 60 commits include deposits
on both sides, refills, a zero amount, both closing orders, replay and
a single transaction paying both owners. The 66 rollbacks include
wrong authority, changed or elapsed expiry, bad domain, insufficient
funds, overflow, a bad payout destination and a final failure after
both transfers. Separately, 66 candidate-only rejections cover
unsupported ledger accounts, expiry at resolution, inconsistent
custody, blockers, lien, claim, reserve and credit data. Two Z3
checks cover conservation on deposit and on both payout orders in
the integer model. They do not prove all emitted code correct.

The scope assumes a valid matched history, one nonzero mark move from
zero K, both sides already refreshed, positive remaining principal
and a solvent full-rate reserve. The checked u128 intermediate for
quantity times absolute K must fit. The experiment excludes provider
ledgers, stale or impaired backing, prior liens, open funding, bankruptcy,
residual receipts, haircuts and multiple simultaneous winners. It
validates both token accounts even during a zero payout. Rust may
omit those accounts when no funds move. This image is separate from
the existing principal-only settlement and the active refresh images.

With ROOTBIT_HOME set to the tested compiler checkout, run

~~~sh
python -I tests/check_claims.py
python -I tests/check_claims.py build
python -I tests/check_claims.py build --reference-only
~~~
