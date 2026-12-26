# Distinguish an abandoned asset from market recovery

## Contract

Start with a public initialization and paired trades. Freeze one
asset using the authorized lifecycle action. Its owners need not
cooperate. A different signer may force a reduction (64) only once
the asset's shutdown delay has elapsed and before the market-wide
oracle staleness threshold. Apply the smaller of the requested size
and the matched exposure. Charge no trading fees, leave adjacent
legs and balances intact, and compute both certificates again.
A second reduction can remove the remaining quantity. The signer
must not be able to advance either clock with an input hint.

At the market staleness threshold, permit a caller without an admin
signature to resolve the live market (39). Consume no backing and
change only the mode, frozen slot, market clock and stale flag.
Check the two token payments, then check that a later error rolls
them both back. Keep an irreversible recovery declaration separate
from this solvent path. If the reference rejects a settlement after
entering recovery, require the exact rejection and unchanged state.

Use ordinary checked account fields, the paired-position validator,
typed market records and the authenticated slot. No account repair,
balance substitution or special compiler instruction is allowed.

## What can exit

The [pinned wrapper](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs#L6356-L6471)
accepts `ForceCloseAbandonedAsset` for an asset in lifecycle 5 while
the market is still live. A three-slot exit delay after shutdown at
slot 1 first permits forced reduction at slot 4. The last permitted
slot depends on the *market's* last good oracle slot. Shutting down
instrument zero updates this clock. Shutting down a different instrument
only advances that asset's clock. With a staleness policy of 1,000
slots, permissionless resolution first succeeds at slot 1,001 or 1,000
respectively. The test tries both sides of each boundary.

Four histories start from empty accounts with 1, 3 or 14 configured
instruments and 1, 5, 32 or 14 allocated slots. The last history opens
all fourteen positions before shutdown. The payer is distinct from both
owners and forces a partial close, then a capped close with accounts
in reverse order. One capped close reaches the same state. After
[permissionless resolution](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs#L9751-L9775)
and the delay, both unsigned owners receive their principal through
the token program. All position blockers disappear. Only insurance
remains in the vault.

## Why market recovery stays locked

In the pinned engine, [declaration](https://github.com/aeyakovenko/percolator/blob/143e68c4917ed0400a27b952f036a5677047cd84/src/v16.rs#L11485-L11508)
sets the market mode to recovery. The other engine transition,
[resolution](https://github.com/aeyakovenko/percolator/blob/143e68c4917ed0400a27b952f036a5677047cd84/src/v16.rs#L14983-L14999),
explicitly returns `LockActive` from recovery. No public transition
back to live or resolved mode was found for the same initialized market.

Each of the three [outstanding debts](CYCLE_RECOVERY.md) is reached
through ordinary instructions. While the debt is pending and the market
is still live, waiting for staleness without declaring recovery permits
tag 39 to resolve it. The debt and vault remain unchanged at that point.
This comparison stops before paying a market with pending debt.
On a separate continuation, a zero-hint Crank first declares recovery.
Even after the staleness threshold, tags 39, 64, 19 and 30 all revert.
We preserve that behavior and make no claim of an exit from mode 2.

## Evidence and limits

Run `python -I tests/check_recover_exit.py` with the
[economic program's dependencies](ECONOMIC_CYCLE.md#reproduce). Append
`build` for direct comparison with the pinned Rust ELF or
`build --reference-only` for Rust alone. The common transcript has
92 commits and 72 rollbacks with SHA-256
`2373b2af2485dfbc0a13d03d54be4e8b4f0c4eea3d499f9bc2e8c5a6b8510770`.
The force handler uses six dynamic assignments covering ten checked
words in both compiler modes. Four discarded local controls alter a
book, a neighboring insurance budget, a certificate or a position.
Each must reject without an inner instruction.

The forced close profile requires two matched portfolios, one shutdown
and manual prices without funding, pending loss or prior claims. It
checks the full book, both position masks, margins and equity. The
ordinary trade handler cannot stand in for this operation. Owners do
not sign and there is no fee. The same checked position-pair validator
applies to both paths.

Two additional signed messages **fail strict equivalence** on the
fourteen-position history. The [diagnostic](../tests/check_recover_exit.py)
pins each message and each side's distinct receipt outside the common
transcript. Both Rust failures report `ProgramFailedToComplete` on
instruction 2 at exactly 1,400,000 CU. The [CU policy](CU_EQUIVALENCE.md)
classifies this as ambiguous. It does not prove exhaustion.
The [expanded sweep](CYCLE_BUDGET.md) reproduces both messages and
locates the first differences at two signed limits.

| Signed transaction | Pinned Rust | Rootbit |
|---|---|---|
| Partial, capped, then repeated forced reduction | Rollback at instruction 2 | Rollback at instruction 3 with `Custom(18)` |
| Both payouts after one leg was removed | Rollback after one inner token call | Commit after two inner token calls |

Two separate payouts agree on both engines, with thirteen remaining
legs per owner. The Rootbit atomic payment reaches the same nonpayer
state as those separate payouts. Separate transactions have different
signed bytes, fees and atomicity, so that result cannot turn the
original mismatch into a passing comparison.
