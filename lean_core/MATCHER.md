# Selector 23 with a maker-selected CPI

Reference revision `54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd` of
`aeyakovenko/percolator-lean`, Core `TradeWithMatcher` and
`TradeWithMatcherPointers`. The checked-in Core ELF is pinned by SHA-256.

* **OnlyIf**. A taker signs for a different maker's portfolio on the same
  DEX. The maker must select the context. Its owner names the external
  program. The CPI receives the writable context, read-only maker portfolio
  and read-only instructions sysvar. The payload contains the incremented
  nonce and one ordered quote request per traded market. Limits stay local.
* **Works**. A single route covers zero through sixteen markets with
  up to eight active orders in one CPI. `matcher_book.py` composes the
  selector 23 account checks, offer and acceptance with the same Rootbit
  source that computes trades and settles portfolios in `trade_book.root`.
  On a sale the fill receives buyer and seller positions in economic
  order. Slot ownership and the final cash checks remain in taker and
  maker order. The tests include partial fills, closing, reversal,
  fees, cut sides, insurance credit, unpaid gains and pending losses.
* **Effect**. Core validates the reply marker, status, nonce, quantity,
  price, limit and reduce-only condition. The tests compare the full CPI
  request and ordered accounts, every tracked application account, exact
  instruction errors and rollback, including later failures after one or
  more successful calls. Fees, return data and application logs must agree.

Set `ROOTBIT_HOME` to a Rootbit checkout with owner-bound invocation and
bounded group support, then run `python tests/test_matcher.py -v`. The
standalone harness checks a two-selector image and runs 167 signed histories
in isolated LiteSVM banks. Of these, 118 succeed and 49 reject. They include
256 inner calls to separately compiled Rootbit responders. Three histories
combine selectors 12 and 23, including a failed order that rolls back a
successful liquidation. To repeat on a linked Core image use
`matcher_cases.check_matcher(lean, image)`,
`matcher_cases.check_matcher(lean, image, bulk=True)` and
`matcher_book_cases.check_book(lean, image)`.

## Why carry a slot through the call?

The first pass validates strictly increasing market numbers. The next
pass looks up each open position once, verifies cached values and saves
one four-bit slot index per offer and portfolio. A zero-size leg still
contributes its required checks and credits before the call. An index
of eight means that settlement needs a free position. The preflight
does not reject that request early.

Only the quote context is writable by the responder. The caller keeps
the two portfolios and ordered market accounts. After validating the
context and nonce, it can reuse those slot indices, then read the live
financial fields and settle only the quoted legs. For a nonempty book,
it scans the original vacancies in descending order to consume the
lowest free index first. An empty book starts with all eight slots
available. Each slot has a corresponding bit in the final settlement
mask. Closing a position cannot replenish the queue during the same
instruction. The two purses settle before any released slot is reusable.
Changing CPI privileges, order uniqueness or release timing would
invalidate this argument.

An earlier design prepared vacancies before validating the request.
It reduced aggregate CU but raised the cost of an empty order and some
early errors. Deferring the work until the reply removed those
regressions on this corpus. See [the wire and scale report](MATCHER_SCALE.md).

`tests/test_matcher_slots.py` checks all 256 occupancy masks and 39,203
eight-step sequences in a bounded Python model. The 26,333 exhausted
sequences test the sentinel. Three additional signed transactions on
the linked image exercise distinct sparse slots and rollback after CPI.
The model enumerates existing positions in one canonical order.
It is separate from the signed VM count.

Seven more signed controls check two interactions. On either side,
unpaid credit from a zero-quantity leg covers an eight-unit initial
margin gap when its pool holds eight units. With seven the whole
transaction must roll back with custom error 107. In the other three
cases, the matcher is called even if the book has no free position.
After a valid reply header, the leg must have a place before its quoted
quantity is checked. With seven occupied slots a zero fill returns
`InvalidAccountData`. With eight, both a valid fill and a zero fill
return `InvalidArgument`. The original control ELF returned the wrong
error in the combined case. These seven checks compare the candidate
against Lean separately from the historical cost gate.

## Limits

The two responder programs are test fixtures. They do not implement the
production PropAmm or LimitBook. The tests do not establish equivalence for
arbitrary external programs. The shared order book checks a constrained
market domain, including contracts no larger than raw basis, maintenance
margin no greater than initial margin and rates up to 10,000 bps.
Unsupported states can reject with custom error 201. The caller adds a
self-invocation restriction and rechecks the external owner after CPI.
The 47 successful settlement histories still consume 2.56% more
aggregate CU than the pinned Lean program. The [full results](INTEGRATED.md)
separate this remaining cost from the savings on other workloads.
