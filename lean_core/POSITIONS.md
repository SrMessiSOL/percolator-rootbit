# Checked per-position operations

## Contract before implementation

Use the immutable [Core selector table](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Program.lean)
and its [packed layouts](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Records.lean).
Each 904-byte portfolio has eight 96-byte places after byte 136. Test
all eight indices. Preserve the other places and every unrelated account.
Require exact status, event, rollback, fees and inner instruction traces in
signed bank replays. Isolate and record any difference.

* **7, withdraw collateral.** Read the seven fixed accounts followed by market
  records in any order. Only active, non-flat places need a lookup. Match
  the full key, then check the program, size and marker. An alias before
  the first match fails. An alias after it does not affect that lookup.
  Require settlement against the correct side, freshness on active markets
  and matching ceiling-rounded margins, including the extra amount on
  reduced positions. Reject a short lock or aggregate shortfall before
  moving any token. Debit free capital only. The vault signs the payout.
* **13, clear a settled position.** Select the first active place for the
  market identifier. Validate the public key and index. While the market is
  active require the floor-rounded remaining contracts to be zero.
  During wind-down subtract the surviving contracts. Release the lock,
  reduce open interest and margin totals, remove the position and preserve
  any claimable gain in a flat place.
* **17, claim a resolved gain.** Validate the selected place, DEX and market
  key. Require a flat position with no raw units or lock. Credit the
  floor-rounded entitlement, deduct the gain, clear all 96 bytes and
  distribute remaining funds on the final claim following the same rules
  as resolution. Preserve all four recipient cases and overflow behavior.

The previous compiler already supported bounded loops, key comparisons,
checked wide arithmetic and verified writes to a variable account suffix.
The missing operation was selecting an owned read-only account from a
trailing list by key. The [withdrawal](withdraw_collateral.root) now uses
a scoped lookup with a maximum of 248 trailing records after the seven
fixed roles. This declaration bounds the generated scan. The signed tests
exercise up to 20 trailing records. The loop index bounds address
arithmetic. It cannot prove membership, eligibility, fresh prices or
sufficient margin. Those checks remain live.

## Linked checks

The [runner](check.py) checks the physical sites in the final dispatcher
against an explicit inventory. Repeating a loop does not add a site.

| Selectors | Scalar reads | Dynamic writes | Scoped lookup |
|---|---:|---:|---|
| 5 | 0 | 1 | Clear portfolio from byte 72, no lookup |
| 6 and 8/24 | 4 | 0 | None |
| 7 | 21 | 0 | Portfolio key to market of exactly 456 bytes |
| 13 | 10 | 6 | None |
| 17 | 5 | 1 | None |

The [new routes](PRICE_REFRESH.md#linked-inventory) extend this inventory.
Fourteen reads in selector 7 have fixed offsets in the matched account.
The seven portfolio reads in selector 7 and the two position search
reads in selector 13 use loop induction proofs. The other 17 reads in
this table retain guards. In an earlier standalone compile of selector 7, the named
record variant occupied 15,960 bytes and only seven scalar reads appeared
in this inventory. The chosen explicit offsets occupied 14,960 bytes
and retained all 21 checks in the report. Revisit named fields when
their loads have the same independent coverage. These counts exclude
general field accesses and key comparisons. They do not certify a CPI,
the oracle, economic policy or every memory access in the image.

The [clear](clear_position.root) and [claim](claim_resolved.root) entries
write within the selected 96-byte place after the 136-byte header.
Each loop clears twelve words. A positive gain instead uses five stores
on clear, preserving the active flag, reserved bytes, market, entry index
and gain. The [model obligations](invariants.py) check the word bounds
and separation from the seven other places, conservation of free plus
locked capital on release, and conservation of free capital plus the
pool on claim before any final allocation. These obligations assume the
release and payment amounts have passed the balance checks.

## Evidence

The [signed fixtures](position_cases.py) add 41 withdrawals with trailing
accounts or open positions and 87 histories for clearing and claiming.
They also repeat the 38 earlier seven-account withdrawals in the combined
image. These 166 strict matches comprise 82 commits and 84 rollbacks.
The [independent model](position_model.py) reads the raw records and
uses unbounded integers. Tests cover all eight places, both sides, a
reversed list of eight markets, the old eighth-account counterexample,
aliases before and after a match, stale and future prices, cut positions,
wide products, each beneficiary mask and aborts on a second claim after
clear, resolution and the first claim. The [eight further rejections](MARKET.md#tracked-error-differences)
extend the existing two classes of differences in error order. The [CU
table](README.md#measured-scope) includes cases where Lean costs less.

## Reference

* [Readiness](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Position.lean)
* [ClearPosition](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/ClearPosition.lean)
* [Claim](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Claim.lean)
