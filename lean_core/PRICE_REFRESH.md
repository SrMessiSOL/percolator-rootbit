# Price and portfolio updates

## Behavior before implementation

Use the pinned [Core handlers](https://github.com/aeyakovenko/percolator-lean/tree/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl)
and compare independently with the unpadded ELF. Exercise the first
error, ownership, effective signer and writer privileges, both halves of
every identity, boundary rounding and reversal of earlier writes on failure.

* **4. Update oracle.** A writable active market and its signing oracle
  supply an eight-byte little-endian price after the tag. Require a later
  slot. For an open market, apply the reduced first-slot step, then bound
  funding by the remaining move budget. Update both index/remainder pairs
  and carry the signed unpaid premium forward. Preserve all other bytes.
  Include zero interest, partial cuts, old residuals, clipped funding,
  decay, both signs and a later failing instruction.
* **10. Refresh.** Check the DEX, writable portfolio and ordered writable
  markets. Each market must name that DEX and match one active position
  by number and key. Allow a gain on a later position to cover an earlier
  debt. Rebuild locks from the surplus in market order. Clear a fully paid
  flat place. A missing, duplicate or unexpected market, an unpaid debt
  or arithmetic failure must leave the complete transaction state intact.

A checked arithmetic entry can read the stored fields by name and obtain
the runtime slot through `clock_slot()`. Refresh also needs bounded
record access, dynamic word writes and mutable market records. A
read-only lookup alone cannot implement that effect.

## Price model and tests

[update_oracle.root](update_oracle.root) follows
[NewPrice](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/NewPrice.lean)
and [Funding](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Funding.lean).
The paying side reflects the prior remainder around `parts - 1` before
adding the nonnegative product. Reflect the final remainder back. This
implements subtraction rounded toward negative infinity using unsigned
arithmetic. The [model](price_model.py) uses signed products and Python
divmod in place of this transformation. The [Z3 check](invariants.py)
proves the reflected carry and residual step given a nonzero divisor and
two reduced residues.

[86 signed histories](price_cases.py) cover 63 successes and 23 rejections.
A fixed alias first returned 109 in Rootbit. The reference returned 1.
The dispatch contract now maps that pair specifically. The limit on
notional is tested at equality and one unit above the cap. The funding
path assumes protocol-shaped premium, decay and residual debt fields.
Arbitrary forged records that wrap the Lean UInt64 premium calculation
can instead trigger checked overflow here. These tests make no claim
about an external feed or price authenticity beyond the specified signer.

## Refresh model and tests

[refresh.root](refresh.root) implements
[PortfolioWalk.refresh](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/PortfolioWalk.lean)
with one pass over the owned market group. The independent
[model](refresh_model.py) first settles all positions, pays debt in
order, then allocates remaining free capital to locks. The program
instead computes the provisional full debt payment at each market. This
is valid because a successful refresh always pays every debt. It defers
errors from that payment until after testing aggregate solvency. Market
IDs must be strictly increasing and each key must match its stored
position. A later market cannot observe the earlier market's data.
There is no CPI. An unsuccessful transaction rolls back all effects.

A three-bit digit per matched place records the market order. The second
portfolio pass distributes free capital in that order, even when the
physical positions run in reverse. The final pass sums all eight stored
lock and margin words. The first implementation summed only active
positions. The pinned ELF included inactive words and even returned
arithmetic overflow for large inactive values. Both cases now have
regression fixtures. The [solvency step](invariants.py) proves that
paying a debt first and adding to the lock only from the surplus preserves
the balance under its stated assumptions.

The ABI reserves room for 253 trailing accounts after two fixed ones.
A count check against the eight physical places restricts the group to
eight before any market dereference. This preserves error 122 on excess
records. The [58 signed refresh histories](refresh_cases.py) include
36 successes and 22 rejections. They include two refreshes over all
eight markets, clipping, outstanding gains, insurance lending and
rejection after an earlier market changed. All 36 successes consume fewer CU than Lean
in this sample. The search stops loading records after the first match.
A zero lending rate proves zero credit. Without an unpaid gain no payment
is possible, even when other claims exceed the pool. Skip debt collection
for zero debt. Preserve the lending check on every nonzero rate and sum
nonzero inactive words. Compare the full costs in the
[combined image](README.md#measured-scope).

## Linked inventory

In the [combined image](check.py) the existing handlers contribute 40
explicit scalar reads, eight dynamic writes and one scoped lookup.
The seven dynamic portfolio reads in collateral withdrawal and the first
two position reads in clearing now use a proved induction interval.
The key lookup has the same eight-iteration bound and 96-byte stride.
The checker also requires the induction proof for six refresh reads
and all 26 direct trade reads. Each proof is bound to its expected
field offset in a 904-byte portfolio. The first refresh scan reads
offset 136. The market search reads 136 and 144. The final sums read
208, 216 and 224. Five selected reads use the checked index of the
first matching market. Two reads in the lock pass use the remainder of
the saved order modulo eight. In each case the verifier checks the
establishing instruction on the linked path, the unchanged private slot
and the complete field extent. The seven sites do not need a second
dynamic length check. The key comparison and stores retain their own
guards. The [liquidation](LIQUIDATION.md) path adds six induction reads,
six selected reads and two guarded reads. Across the complete image
there are 47 induction reads, 13 selected reads, 14 market prefix reads
and 19 other guarded reads.

| Route | Scalar reads | Dynamic writes | Group |
|---|---:|---:|---|
| 4 | 0 | 0 | None |
| 10 | 13 | 7 | One validated writable pass, 456-byte records |
| 11 | 26 | 18 | Zero, one or two fixed markets |
| 12 | 14 | 8 | Two ordered passes over the same writable markets |

The verifier checks the compiled sites against this inventory, including
the 136-byte portfolio header for refresh and the two 184-byte prefixes
for single-market trade. The empty-market route adds eight induction
reads. The paired handler uses fixed fields. Field assignments in each market are ordinary direct accesses.
A local bounds check does not certify the complete protocol.

Eight further [combined histories](refresh_cases.py) test both price
directions. Six commit. Two reach a second update in the same slot
after a fill, price update, both refreshes and another fill. The late
rejection restores both portfolios and the market while preserving
the earlier event in the receipt. See the [measured scope](README.md#measured-scope)
for the cost and exact counts.
