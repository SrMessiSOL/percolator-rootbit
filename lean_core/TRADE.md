# Direct trade over zero, one and two markets

This page describes the historical control. The [integrated build](INTEGRATED.md)
uses `trade_book.root` for up to sixteen markets. It checks all three of
the historical trade exclusions as successes against Lean.

## Expected behavior

The [pinned trade](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Trade.lean)
accepts a DEX, two writable portfolios, two distinct signing owners, then
all required writable markets in market-number order. An order is 18
bytes after the selector. The two reduce-only flags, quantity and price
must represent a trade both owners authorized. Zero price selects the
current mark. Check owners, market identity and stored positions before
moving open interest. Preserve unrelated records. Match both sides'
capital, locks, margin, fees, position counts, instruction status and
application logs, including rollback if a later instruction fails.

Select by account count, then require a prefix of 1, 19 or 37 bytes.
Ignore suffixes. Never recover from a failing second order by executing
only the first. With no markets the eight places in each portfolio must
be inactive. Recompute all three header sums, including dormant words.
For two markets begin with symmetric, settled positions in slots zero
and one in market order, or empty slots. Limit fills to the mark with
no fees, no prior cuts and no insurance lending. All remaining places
must be empty. Reserve both positions until the end of the instruction.
Release excess collateral across markets before checking aggregate
initial margin and freshness on both sides. A later stale price or
bad order must revert earlier changes. The Lean limit is 16 markets.

## Credit limits even when no gain is pending

When no trader has an unpaid gain, the reference still evaluates
[poolFunds](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Settle.lean).
Reject a lending quotient outside u64 and a pool plus available insurance
above the u64 maximum. A full pool plus one unit of lendable insurance
must fail for an opening, a zero-size check, a stale close and a wind-down
close. Earlier order and margin-cache errors must retain their precedence.

In this settled, uncut profile, neither leg has unpaid gains. Both sides
use the same unchanged pool. Compute the limit once, cap available credit
by remaining insurance and preserve the first error by applying the
result after the order checks on a fill or after both margin checks on a
zero-size order. A zero lending rate proves the additional credit is zero.
The signed controls include saturation of insurance plus previous loans,
downward rounding, the exact capacity boundary and both overflow paths.

## Supported domain

Closing an existing pair must clear the complete 96-byte position on
both sides even when the portfolio matcher is nonzero. Preserve the
two matchers byte for byte. A subsequent fill may reuse the first
position and store the actual market key. A late bad price must undo
the clear and every earlier write in that transaction. Compare a
first-position close against a later-position close with distinct
matcher values in the same transaction. Use a typed zero key for the
fixed key field and keep the bounded word clear for later records.

[trade.root](trade.root) implements the six-account profile of selector 11.
Two portfolios each have eight possible slots. Each can hold at most one
active position here, in the passed market. A bounded scan validates the
market number and public key and locates the slot. New positions use the
first slot, since all eight slots must be empty at that point. Its public
key fits a typed field. Other positions keep the key already matched.
Every dynamic store targets the suffix beginning at byte 184. The
[linked checker](check.py) inventories nine scalar reads and nine dynamic
word stores per portfolio. Key comparisons, zero spans and fixed fields
fall outside those particular inventories.

The supported domain includes both opening directions, adding, reducing,
closing, crossing through zero, transferring contracts and checking a
zero-size order. It requires settled, uncut positions without unpaid
gains. Fees, price differences, initial and maintenance margins round
against the traders. The premium includes elapsed slots before a new fill
moves it. The [model](trade_model.py) uses signed whole quantities and
sums elapsed premium one slot at a time. It checks conservation of
capital plus locks and fees. The program uses separate long and short
quantities and a closed-form premium calculation. As in the pinned ELF,
a successful direct trade emits no application log or CPI.

[Signed fixtures](trade_cases.py) include 70 commits and 42 rejections
compared strictly against the Lean ELF. These include all eight physical
positions on both sides, opening then closing in a single transaction,
reversals, exact caps, both premium signs, late rejection after successful
writes, signer and owner failures and a duplicate leg. Compare the
combined image in the [runner](check.py) for actual CU.

## Account count and aggregate margin

The [no-market entry](trade_empty.root) reads every active byte before
summing all lock, maintenance and initial words, including dirty inactive
ones. Both headers reset on success. The [two-market entry](trade_two.root)
uses a common two-iteration calculation. Its checked type describes two
18-byte orders. Each fixed position holds one leg of a fully funded
opposing pair. An empty market has no open interest. Otherwise these
two traders own all the contracts and the cached locks and margins must
be current. Both markets are active and all other physical slots are
zero. An order can leave a market unchanged, increase, reduce, close
or reverse its pair. Reject unsupported slot placement, including a
first-ever trade in only the second market. Keep any nonzero matcher keys.

The profile bounds old and new positions at a billion units, order size
at two billion, price at ten billion and minimum margin at 10^14.
Notional products fit a word under these limits. Each upward rounding
happens separately. No trading fees, premium updates, lending, gains,
losses, price differences or cuts can change a trader's total value.
Thus either market's released lock can fund the other. The two signers
may have different capital. A new exposure on either market requires
both portfolios to cover the combined initial margin and all involved
prices to be fresh. Stale unused markets do not count.

The [aggregate model](paired_model.py) uses signed positions, recomputed
records and whole-portfolio conservation. [Signed cases](paired_cases.py)
supply 25 commits and 21 rollbacks, including the exact formerly
unsupported two-market opening. One transaction opens, refreshes both
owners and closes. Another undoes that sequence after a late refusal.
Tests exercise count-dependent minimum lengths, unused suffixes, a
missing signature, ordering, aggregate margin and capacity boundaries.
The CI report separates this mixed arity suite from the earlier
single-market sample.

## Deliberately uncovered cases

Three additional histories must succeed on Lean and roll back on this
partial implementation. They stay outside the matching sample.

* Three passed markets with three valid orders trigger InvalidArgument.
* A changed settlement index and a prior side cut trigger Custom(201).

The former single-market nonzero-matcher exclusion now participates in the strict
suite. The fixed key clear writes four zero words directly. The previous
approach required a zero-filled matcher to supply the value. The signed
controls include two nonzero matchers, the first and last places, reuse
after a close and rollback of a close after a late bad price.

Custom(201) is a local unsupported-state guard. It also excludes flat
gain records, dirty inactive margin words, out-of-profile fee or margin
rates, and malformed side balances. One rejection may preempt a different
Lean error on inputs with multiple failures. The port of the
[reference fill](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/TradeFill.lean)
must still be extended to matched settlement, cut sides, all market
passes and per-portfolio aggregate credit before counting selector 11 as
complete. Selector 23, which invokes a matcher, is separate.
