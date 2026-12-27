# One-market direct trade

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

The existing checked language expresses a fixed market and two positions
through packed accounts, unsigned arithmetic and bounded position scans.
A variable list of up to 16 **writable** markets needs count-dependent
instruction decoding and a writable multi-pass traversal. Scoped key
lookup is read-only. Keep the single-market experiment separate from any
claim of full selector coverage. The number of passed market accounts
determines the minimum payload length. Reject additional market accounts
in this experiment. The pinned Lean ELF ignores any extra payload after
the required order. Signed cases confirm this for 1, 18 and 289 bytes.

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

[Signed fixtures](trade_cases.py) include 65 commits and 41 rejections
compared strictly against the Lean ELF. These include all eight physical
positions on both sides, opening then closing in a single transaction,
reversals, exact caps, both premium signs, late rejection after successful
writes, signer and owner failures and a duplicate leg. Compare the
combined image in the [runner](check.py) for actual CU.

## Deliberately uncovered cases

Four additional histories must succeed on Lean and roll back on this
partial implementation. They stay outside the matching sample.

* Two passed markets with two valid orders trigger InvalidArgument.
* A changed settlement index, a prior side cut and a nonzero matcher
  while closing the first position each trigger Custom(201). The last
  case needs a general way to write a zero public key. This version
  copies the matcher only after validating that all 32 bytes are zero.

Custom(201) is a local unsupported-state guard. It also excludes flat
gain records, dirty inactive margin words, out-of-profile fee or margin
rates, and malformed side balances. One rejection may preempt a different
Lean error on inputs with multiple failures. The port of the
[reference fill](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/TradeFill.lean)
must still be extended to matched settlement, cut sides, all market
passes and per-portfolio aggregate credit before counting selector 11 as
complete. Selector 23, which invokes a matcher, is separate.
