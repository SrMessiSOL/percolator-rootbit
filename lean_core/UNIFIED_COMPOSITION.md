# Composed verification and positional CPI lowering

Compiler pin: bf5602b552c25ff3e4c10f2fd466f21c325be93e, descended from the unified #125 compiler and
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
