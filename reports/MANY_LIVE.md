# Three marked positions

This report records the original three-position case. The current
[counted route](VARIABLE_LEGS.md) also covers four to fourteen marks.

## Expected behavior

Start with two funded portfolios, three public trades and three authenticated
marks. A tag 5 instruction with three distinct zero-feed observations must
match the stored instruments in any order. Validate the whole dense prefix,
empty spare records, book quantities, unused slots, credit backing and prior
margin certificate. Recompute initial and maintenance requirements separately
per leg, including their different floors. Charge losses upward and credit
gains downward per instrument. A further crank on the freshly deficient
portfolio reduces its first stored leg. Preserve the other two legs, every
unrelated market slot, the peer and the token vault. A late invalid observation
must roll the transaction back.

Use the existing bounded loop, indexed record views and checked arithmetic.
Keep this experiment inside the port. A new compiler primitive would require
a separate language need and independent evidence.

## Contract and arithmetic

The [handler](../src/many_live_v16.root) adds a 19-byte variant with the same
three accounts as the two-observation layout. Each portfolio instrument
must belong to the supplied set. Both sets have three distinct members.
Therefore the loop visits each requested book exactly once. It takes the
first leg from storage, independently of hint order. It checks both opening
requirements before refresh and the new requirements before liquidation.

For each nonempty leg let `N = ceil(abs(q) * mark / 1_000_000)`. Each
requirement is `max(floor, N * bps // 10_000)`. Reserve maintenance for the
two surviving legs. If cash cannot also cover the first leg's minimum,
close that leg, reset the opposite accumulator, and retain any remaining
deficit. Otherwise, for available cash A and maintenance rate r, the
largest admissible notional is `((A + 1) * 10_000 - 1) // r`. The largest
quantity is this limit times one million divided down by the first mark.
The tests use the original forward formula on that quantity and on one
more atom. This also checks floor-dominated and nonintegral cases.

## Evidence

The [replay](../tests/check_many_live.py) covers six histories, each with all
six hint permutations. Both portfolios serve as debtor, including markets
with 14 active instruments in 32 allocated slots. Initial and maintenance
rates include 90% and 80%, 86.71% and 71.43%, and 100% for both. Three
histories reduce the first leg partially. Two close it completely, one
leaving a deficit and one clearing it. One healthy debtor stays unchanged
on a second crank. The fractional case debits 129,607,471 atoms and credits
129,607,468. The three excess atoms stay in their respective domains.

Rust and the linked image matched on 90 commits and 24 rollbacks. The
signed receipt digest is
`b623aae328e0d64803a3399d9eab83d7c88403340660c3ebc544e89187692eff`.
Another 42 local rejection tests perturb one stored field each, verify
custom error 14 and rollback, and produce no reference receipts. Both
compiler modes map all 66 dynamic word stores to 42 assignments.

With both sharing passes enabled, the 33-route image measured 2,262,296
bytes. Removing only the three-observation route and its local error map
from the same recipe produced 2,140,944 bytes. The incremental cost was
121,352 bytes for this build. Shared code makes the incremental cost
dependent on which other routes are linked.

## Boundaries

The first attempt lowered margin rates while retaining a 100% movement
limit. Rust rejected that configuration. The replay uses 30% movement,
one slot, a common opening mark of 1,000,000, quantities up to 1,000,000,000
and no funding or liquidation fee. The guard requires a sufficient
solvency envelope and the partial reset factor must stay at least 10%.
The initial target loses on all three instruments, covers all losses from
principal and has no prior credit. Crediting the peer and liquidating the
debtor start from separate continuations. Four or more simultaneous marks,
mixed gains and losses within this layout and further liquidation rounds
remain outside this evidence.

The source expander permits one include level. Splitting open record views
between many top-level files would obscure their scopes. This profile
keeps those views together and reuses the existing record definitions.
The duplicated checks and the cost of another wire width justify measuring
shared implementations before extending this pattern to more widths.
