# Permissionless liquidation and close expiry

## Expected behavior

Start with an authenticated loss already realized by the pinned Rust engine.
A keeper submitting tag 5 with no observations must restore maintenance with
the engine-selected reduction. Search only the proportional margin interval,
including exact integer rounding, fee cap and collateral constraints. If no
allowed partial reduction exists, close the leg. Preserve custody, collateral
and the untouched counterparty account. Track both sides' effective interest
even though the peer has yet to materialize the reduction.

An insolvent account must clear principal first, then draw only the opposite
domain's insurance and book the residual against that domain. If one public
chunk cannot cover it, return RecoveryRequired and roll the transaction back.
A different input with an outstanding close ledger can commit recovery after
its deadline. Only authenticated time can cross the deadline. Distinguish
these two outcomes and keep synthetic pending states separate from reachable
Rust histories. Reject missing writability and late failing transactions.

Express these rules with existing checked arithmetic, bounded search, record
views and transaction rollback. Keep the original full-close profile as a
separate control. Compare exact wire, error, fees, CPI and account images
with the pinned V16 Rust program before considering the implementation.

## Decision

The [handler](../src/distress_v16.root) uses the current checked language.
The two-byte recovery reason was too small for an independent record view.
The local market header now declares both bytes as fields. The dynamic book
uses one mutable view. Epoch stores occur after that view ends.

* [Search](../src/distress_search.inc) follows the engine's partial-close
  upper bound. Convert the floor to notional, then find the smallest
  remaining quantity that reaches it. Check this endpoint first because a
  larger reduction can cross the floor while increasing the fee. Bisect the
  permitted prefix with an explicit limit of 32 iterations for quantities
  up to one billion. Use ceiling division for both notionals and fees.
  The control checks that the selected size restores maintenance and that
  one less unit fails in the partial fixtures. It makes no global optimality
  claim about a discontinuous fee function.
* [Apply](../src/distress_apply.inc) decreases effective interest on both
  sides while preserving the absent peer's stored loss weight for a partial
  reduction. Update the opposite ADL factor by floor division. A factor below
  10^14 puts that side in drain-only mode. Full close starts an epoch reset
  for the opposite side. Only paid fees move from capital to insurance.
* For bankruptcy, check the signed K loss against crystallized principal
  plus debt. Draw from the opposite insurance domain, whose stored budget
  remains intact while its spent counter increases. The aggregate remaining
  budget decreases. Book any uncovered loss times 10^21 divided by the
  peer's weight into the reset epoch's B numerator, preserving the remainder
  as dust. The close ledger records gross debt, insurance and booked loss.
  The lock remains active. The postcondition for these histories is
  `vault = total capital + insurance + crystallized principal + insurance drawn`.
* [Expiry](../src/distress_expiry.inc) checks the pending barrier, market,
  domain, outstanding residual and configured deadline before moving the
  market to recovery with reason 4. The clock must be strictly past the
  deadline. A caller-supplied timestamp cannot force the transition.

## What the reference actually permits

The one-chunk durability preflight fails at 129,949,999 atoms for a residual
of 129,950,000. Error 23 rolls back the attempt to set recovery mode.
At exactly 129,950,000 the same debt fits and the close commits. Reusing
that rejected transaction as evidence of a persisted recovery would be
incorrect. A separate test constructs a pending ledger and matching barrier
on each of two reachable predecessor images. The pinned Rust wrapper accepts
the expiry path on these supplied states. Their reachability through ordinary
public instructions remains unproven.

The profile assumes Rust-created, freshly certified, single-leg losses with
one market slot, one peer, zero starting K, pristine domain budgets, zero
funding and an authenticated mark equal to the effective price. Quantity
and absolute maintenance floor are bounded by 10^9, price by 10^8 and
capital by 10^11. Liquidation fee minima and keeper rewards must be zero.
The experiment omits multi-leg selection, previous reductions and insurance
spending, prior close ledgers, stale refresh, B settlement on the peer,
recovery exit and resolution. The guards establish local conditions within
this profile. They cannot validate arbitrary account histories.

## Reproduction

Set `ROOTBIT_HOME` to the reviewed checkout. The first command uses the
[frozen seeds](../tests/distress_states.json). Supplying the build directory
checks every seed against a new Rust execution. The last command also
compares Rootbit and Rust directly and varies prices, quantities and fees
in an extra 48 deterministic live comparisons.

~~~sh
python -IB tests/check_distress.py
python -IB tests/check_distress.py build --reference-only
python -IB tests/check_distress.py build
~~~

The [test](../tests/check_distress.py) binds complete account images, signed
messages, fees, errors and inner calls. CU usage is excluded from these
digests. Test results on the standalone handler follow.

| Input set | Commits | Rollbacks | SHA-256 |
| --- | ---: | ---: | --- |
| 13 Rust histories | 24 | 26 | `12242efbd938f5db4a761947ff7e3c0ee0a64e56757b9e3809b926aaa42bf6e1` |
| Two constructed pending ledgers | 4 | 6 | `09a66c9f8ceeb2333902ffdd2b3b8323eb7a5e710e2ca5f968e7ee2709ff45bf` |

Another 28 model-only controls reject inconsistent principal, initial
margin or recovery domain. The 48 live-only comparisons include 36 partial
reductions and 12 healthy no-ops. The 194,960-byte linked handler has digest
`0f25d1121d547420d494170e6b962bd5c37a5a1cba83d679a898a20202885b73`.
Local dynamic frame checks cover 48 physical word stores in 28 typed
assignments. These checks do not establish whole-program correctness.
