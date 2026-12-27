# Takeover, selector 15

## Promises for one selected market in an ordered list

The reference is [TakeoverProgram](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/TakeoverProgram.lean)
and [Takeover](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Impl/Takeover.lean).

* **OnlyIf**. The taking portfolio's owner signs. Both writable portfolios
  are distinct and belong to the DEX. Supply up to 16 writable markets,
  ordered by increasing number. Every position refers to a supplied
  market by number and key. Request a takeover in exactly one market,
  which must be active and fresh. The taker's other active exposures
  must also have fresh prices. The stored counters and margins are
  current. No refresh can pay either participant a gain. A lock
  is short and the loser fails either the overall maintenance test or the
  three-fifths floor. The taker has no opposite exposure.
* **Works**. Accept a valid nonzero request for either side, in any slot.
  Round against both participants on cut sides. Clamp at the quantity
  needed to restore maintenance. Reject dust and too-small remainders.
  Credit may support initial margin but can never fund the maintenance
  lock. A portfolio with no previous position receives the market key.
* **Effect**. Hand over at the mark. Conserve total free and locked capital
  across both traders. Pay only the lower of the fee and the corresponding
  fraction of the lock. Keep outstanding contracts, counters, insurance,
  gains, trading fees and funding unchanged. Adjust raw basis and the
  number of open positions. Erase empty records, retain unpaid gains and
  recompute both headers. Preserve unrelated bytes and roll back the entire
  transaction on failure. No application log and no CPI.

## Implementation and review

[takeover.root](takeover.root) reads one little-endian quantity per
supplied market. The first pass checks both tables and records their
slot indices in two words. A digit takes four bits, with 8 representing
absence. The largest word has 16 digits and fits a u64. The vacancy list
uses eight four-bit digits, with zero marking its end. The second pass
handles requests in market order before the final cardinality and length
checks. Both arrays hold eight 96-byte records starting at byte 136.
The linked checker covers 38 scalar reads, 19 dynamic write sites and two
owned group passes. The typed instruction reads and direct public key
comparisons are separate from this count.

Current counters imply zero unbooked index change on nonempty positions.
The no-payment check and a fill at the mark without trading fees leave
the pool unchanged. That permits adding the selected market's discounted
credit during the first pass. If the short lock belongs to a current
position, the loser's free balance is zero. The handover redistributes
only the two locks, the taker's free balance and the liquidation fee.

[takeover_model.py](takeover_model.py) uses unbounded integers, position
maps, independent rounding and a conservation assertion. The signed
[cases](takeover_cases.py) compare both executables against this model
for state and rollback. They also require identical errors, failing
instruction indices, fees, return data, application logs and CPI traces
between executables. The 126 histories include all 16 market counts,
both directions, all eight positions, cut sides, price staleness,
insurance credit, unpaid gains, exact dust and floor boundaries, reused
slots, missing rights, extra data and a later failure after a commit.
60 transactions succeed and 66 roll back.

The profile assumes well-formed program-owned balances, basis and headers.
It rejects dormant financial residue in a newly occupied slot and
inconsistent header subtractions. The examples do not establish equivalence
for every corrupt account, competing failures or compute budget. A
successful comparison gives no inherited Lean proof. The larger lists
also cost more compute in some cases. Measure the linked executable
before drawing conclusions from a one-market result.
