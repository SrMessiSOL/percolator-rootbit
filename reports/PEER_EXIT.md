# Voluntary reduction before resolving a partially liquidated pair

## Contract

Start with empty accounts and reproduce a real partial liquidation.
Resolve immediately as the negative control. A peer close in that branch
must still fail with the original counter error even after the debtor
settled. An owner reduction on that resolved branch must fail.

In a separate continuation of the same live liquidation the debtor signs
a reduction of the remaining quantity. Clamp oversize requests to the
position, leave the peer and vault untouched and check the prior epoch.
Resolution should then pay both sides in either order. A late error
must undo reduction, resolution and any token transfers. Enforce the
distinct rounding rules on the two sides. Reset finalization must wait
until the other leg has detached and a retry cannot advance the risk
epoch again. Use existing checked views with no protocol-specific compiler
changes. No successful continuation can start from a failed transaction.

## Reproducing the counter error

In the [pinned engine](https://github.com/aeyakovenko/percolator/blob/143e68c4917ed0400a27b952f036a5677047cd84/src/v16.rs#L15296-L15346)
a solvent resolved leg goes through
[`clear_resolved_close_leg`](https://github.com/aeyakovenko/percolator/blob/143e68c4917ed0400a27b952f036a5677047cd84/src/v16.rs#L12803-L12836).
The [same-epoch clear](https://github.com/aeyakovenko/percolator/blob/143e68c4917ed0400a27b952f036a5677047cd84/src/v16.rs#L2017-L2098)
subtracts the absolute stored basis from the side's effective interest.
In the short-debtor example the long peer still carries 450,000,000
units against 308,566,416 of effective interest. Its stored position count
is one. That count can decrement, but the checked quantity subtraction
cannot. The short peer encounters the symmetric branch after a long
debtor's partial liquidation. The [wrapper maps CounterUnderflow](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs#L119-L150)
to `Custom(25)`. This exact error remains part of the regression.

## A voluntary path while live

1. The debtor signs [RebalanceReduce](../src/peer_exit_reduce_v16.root)
   for the remaining quantity. The engine
   [clamps the request and checks progress](https://github.com/aeyakovenko/percolator/blob/143e68c4917ed0400a27b952f036a5677047cd84/src/v16.rs#L13675-L13721).
   With zero remaining interest the opposite side enters
   [ResetPending](https://github.com/aeyakovenko/percolator/blob/143e68c4917ed0400a27b952f036a5677047cd84/src/v16.rs#L13377-L13444).
   The peer's portfolio stays untouched. Its stored leg now belongs
   to the prior epoch so the clear skips the same-epoch subtraction.
2. ResolveMarket freezes the book. CloseResolved can pay each side in
   either order. The gain rounds down while the loss rounds up. For a
   position of 450,000,003 and a mark change of 223,456 the gain is
   100,555,200 and the loss is 100,555,201. The vault retains insurance
   plus the remaining atom, which stays in the original reserve.
3. [FinalizeResetSide](../src/peer_exit_reset_v16.root) rejects while the
   peer is attached. Once both have settled, the call clears the side mode
   and increments the risk epoch exactly once. No owner signature is needed
   for that finalization. A repeat leaves all nonpayer state unchanged.

The direct resolved branch remains blocked. This live continuation needs
the debtor's signature and separate authority to resolve the market.
The public setup uses the same key in both roles. A different signer cannot
reduce the debtor's position. This experiment does not address an
uncooperative debtor or repair an already resolved market.

## Results and limits

The [replay](../tests/check_peer_exit.py) exercises the short, fee-capped,
long, fractional and DrainOnly cases from empty accounts. In each case
both payments and finalization also commit together with the reduction
and resolution in one transaction. Appending a bad side reverses all five
operations after both token calls. The frozen transcript contains **129
commits and 61 rollbacks**. Its SHA-256 is
`6f1724988cfce36d59e5be5fbe4ca56c3e005ea555abeafe202e759b3f72dcdc`.
Twenty additional local checks alter the loss, peer factor, effective
interest or reserve. They must reject and have no place in the digest.

The reduction handler covers a single debtor and a single unchanged peer
after one partial liquidation, zero funding, integral price moves, a current
certificate and no pending debt. Three smaller requests per case exercise
the proportional update. Multiple successive partial reductions can compound
rounding of the factor and are outside this profile. Recovery after the
final reset, multiple simultaneous liquidation legs and larger positions
remain separate questions. The reset transition is checked on a drained
matched pair. A normal side is a no-op and a draining side stays locked.

Both compiler modes recover 36 dynamic words in 22 assignments on tag 44
and two dynamic words in two assignments on tag 45. To reproduce, use
the [economic environment](ECONOMIC_CYCLE.md#reproduce) and run
`python -IB tests/check_peer_exit.py build`. Append `--reference-only`
for the Rust transcript or omit `build` to replay offline.
