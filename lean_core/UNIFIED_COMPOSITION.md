# Composed verification and positional CPI lowering

Compiler pin: 28db0ad7e42b22e3c2ea888ab9921789070fb687, descended from the unified #125 compiler and
[composition #126](https://github.com/SrMessiSOL/rootbit/pull/126).
The historical baselines and expected full-ELF hash remain unchanged
on purpose. If a new compiler produces different bytes, the old
certificate is not carried over. All active experimental jobs share
the same pin; the historical main and earlier compiler replays remain
as comparison baselines.

## Port CLI

The importer uses actual firstAccount and nextCursor calls, verifies
the exact SSA provenance and immediately preceding nonduplicate check,
and carries the ordered account position into a direct CPI descriptor.
The descriptor remains conditional on valid loader layout, enough
accounts and no layout mutation during the cursor scan. It does not
certify identity, permissions, range, callee effects, or rollback.

Position-derived invocation lowering is ordinary Rootbit. A key pointer
into an identified loader account lowers to its declared account key.
The Init descriptor can emit a complete invocation statement with that
provenance. The other transfer descriptors still need typed scalar
resolution, and signed invokes need seed and duplicate-role lowering.
A repeated CPI meta is kept as an ordered repeated role in the
descriptor, not silently converted to a different account. The fixture
executes only the inferred initialization invocation, not the full Core
handler. Previous independent synthetic fixtures remain separate.

## Verification

Re-run 14 and 22 (existing scoped linked controls), 16 (previous linked
timeout), the prior standalone controls, the independent scalar importer
fixtures, direct CPI position checks and integrated replay. A failed or
timed-out job grants no new certificate. No application logic changed.
No production deployment or universal CPI theorem is implied.

## First composition result

On bf5602b552c25ff3e4c10f2fd466f21c325be93e, [33 compiler tests](https://github.com/SrMessiSOL/rootbit/actions/runs/52859286332), [CPI origins](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52859984691), [linked 14](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52859984893), [linked 22](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52859984771) and [integrated replay](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52859984693) passed. The exact 273144-byte candidate hash remained e813edca29272d99c02fe42fba936bb981dbe5f04ffe51908a4f18b64fd401d8, 174141 CU in 84 transactions vs 211538 Lean. [Resolve](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52859984827) standalone passed all four claims (570 exits); linked OnlyIf exit 96 timed out. The next generic admission-predicate partition splits conjunctions rather than extending the solver timeout. New pin tests must pass independently.

## Resolve certified on exact linked Core

[Resolve CI](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52862130919) on 4b7d8c60bcc6a8b56e73245a1b83bfea3b73f582: linked all four claims proved (205 exits, 18 integer abstraction UNSAT obligations), exact ELF SHA e813edca29272d99c02fe42fba936bb981dbe5f04ffe51908a4f18b64fd401d8; standalone all four proved (570 exits, five integer proofs). [37 verifier tests](https://github.com/SrMessiSOL/rootbit/actions/runs/52861499401) passed. The next revision models explicit fixed prefix-tail extents and exact zero fills; [39 verifier tests](https://github.com/SrMessiSOL/rootbit/actions/runs/52862514156) passed. A new independent NewPortfolio contract tests 904-byte portfolio initialization, including all tail cells and three fixed owner data lengths. No new claim until its CI completes.
