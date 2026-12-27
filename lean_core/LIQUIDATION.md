# Ordered closure of insolvent positions

Implement selector 12 from the pinned [portfolio walk](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/PortfolioWalk.lean)
and [settlement rules](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Portfolio.lean).
Reject an empty or healthy portfolio. Settle every position before
deciding whether a later payment can cover an earlier debt. Apply free
money to debts in ascending market order. Only positions with residual
debt can be closed. Each requires a current active price or a market
winding down. Use the buffer, retire any insurance loan first, apply
the cut to the opposite side only if trading stays active, clear the
whole record and recompute the portfolio headers. A late refusal must
restore even provisional writes in earlier markets. No CPI or event.

Use two complete traversals of one owned group. A nonflat position
always gets its side's current index on settlement. Until the second
pass the old index word can hold its outstanding debt, because the
side and market index remain available and the slot is visited exactly
once. A flat position has zero price movement and zero debt. Preserve
its original entry. Do not apply this rewrite across an invocation or
any observation of intermediate state.

## Evidence and limits

The [independent model](liquidation_model.py) uses a market-number
dictionary and stores complete settlement records. It checks conservation
of free capital, actual position locks, insurance, pool money and buffers.
It counts no cached margin, unpaid gain or insurance loan as extra cash.
It uses the same Python settlement model as refresh, independently of
the generated code. The immutable Lean image supplies the separate
execution reference.

The [signed cases](liquidation_cases.py) contribute 25 commits and
21 rollbacks to the [combined runner](check.py). They cover both
sides, reversed slot placement with one to eight markets, the cut
threshold, depleted buffers, repaid loans and stale or unavailable
prices. A gain from a later market rescues an earlier position. A
healthy portfolio takes precedence over a stale close. A wrong market
key takes precedence over a pending stale close, while an overflow
in the debt payment precedes the price check. The last invalid market
must restore all writes on earlier valid markets.

Two histories immediately refresh the recovered portfolio, once empty
and once with a surviving leg. A third history closes the last position,
refreshes the empty portfolio and tries to liquidate it again. That last
call must reject and undo both previous calls. These are portfolio
recovery cases. Takeover by a different portfolio is a separate selector.

The linked inventory checks the two traversals, 14 scalar read sites
and eight dynamic word stores. It does not establish arbitrary input
equivalence. The [Rootbit source](liquidate.root) currently repeats
settlement calculations also present in refresh. A shared implementation
must preserve the order of failures without charging a healthy refresh
for the extra traversal.
