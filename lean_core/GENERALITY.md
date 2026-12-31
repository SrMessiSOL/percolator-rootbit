# Independent verification expansion

> Historical record for the 54c7ebe ABI. Reproduce these numbers and limits
> from [84c1302](https://github.com/SrMessiSOL/percolator-rootbit/tree/84c1302d6ece68b27dcb60697a200261ab083746).
> See [current scope, commands and verification evidence](REFERENCE.md) for 521fd3c.

The shared compiler is pinned on the single experimental Rootbit line.
The latest generality matrix runs governance, lending and the local SPL
TransferChecked differential workload against a frozen preceding compiler.
These are independent controls, not a claim that every program is certified.
See Rootbit scale/GENERALITY_GATE.md and the exact run artifacts.

The CreateMarket promise uses the independent market-model arithmetic and
physical 456-byte market layout. It controls all 128 bytes of the initial
record region. The first two attempts on the full image and the standalone
image were inconclusive because the symbolic interpreter exceeded its path
budget, notwithstanding the generic fixed-word and path-guard proof tests.
No credit toward selector certification. The next general verifier task
is proof partitioning with full coverage or solver-backed feasibility pruning,
rather than raising an unexplained budget or reducing the admission domain.

Explicit PDA bumps in the existing sign_with form must be an owned u8
account field. The CLI accepts a typed field binding and rejects a bare
input/local; this is not a new language feature. The isolated transfer
fixture supplies a stored bump, verifies exact repeated metadata, receipt,
wrong-bump rejection and atomic rollback. This does not infer the physical
Core load/address or certify all outer handlers. The upstream Lean export
and actual scalar provenance fixtures remain separate evidence.

The Resolve sum invariant uses the same promise SHA as the machine Effect
certificate, verifies a widened sum over all 16 combinations of case
predicates, and requires a concrete missing-credit SAT control. This is a
one-transition proof scoped to the four recorded balances; it is not a
proof of arbitrary transaction histories, SPL custody, or general loop
induction. Only count after exact CI succeeds.
