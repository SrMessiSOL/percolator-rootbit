# Asset shutdown, market recovery and settlement

## Behavior before implementation

A single program should start with empty accounts. Open both sides of
several positions. Enable the stale-price policy, authorize shutdown on
one asset, and let each owner forfeit just that leg. Keep the other
positions and both deposits intact. At resolution, settle both sides
through the original vault. Check rollback when a later instruction in
the same transaction rejects a duplicate detachment or an early payout.

A different path must demonstrate actual market recovery. The existing
zero-hint Crank rejects a bankruptcy larger than one chunk. That entire
transaction rolls back, so it cannot create an outstanding ledger. Use
the public shutdown and owner forfeit instructions on an insolvent
portfolio instead. Consume only the counterparty domain's insurance and
book a single bounded loss. Retain the residual as debt, preserve its
pending barrier and forbid double spending. Crank can commit recovery
only strictly after the deadline, using authenticated time. Test the
ledger, its deadline and the next slot. Keep a rejected resolution
separate from successful payouts on a solvent market.

Use checked records and the existing typed dynamic views for both paths.
The selector stays unchanged. Link the expiry branch with the original
distress handler. Do not add a synthetic ledger to a live history.

## Two different outcomes in the pinned V16 program

**Asset shutdown can end in a payout.** Four histories start with
1, 2, 3 or 14 configured assets and allocations of 1, 2, 5 or 32
records. The largest opens three simultaneous positions on assets 4,
7 and 13. After tag 38 enables the policy, tag 40 action 3 freezes
asset 13 at its effective mark. Asset lifecycle becomes 5 and the market
stays live. Repeating shutdown leaves the two epochs unchanged. Tag 43
lets each owner detach its selected leg. Each call removes one blocker,
one position bit and the corresponding side's open interest and weight.
The other legs retain their complete bytes. Both detachment orders
permit resolution (19) and two signed payouts (30) in one transaction.
The vault retains the insurance balance.

**Market recovery preserves unpaid debt.** In the pinned engine,
`preflight_liquidation_residual_durability` returns `RecoveryRequired`
when the loss exceeds a single chunk. The failed transaction cannot
supply state to a later Crank. Instead, after the authenticated mark
refresh we enable the policy, shut down the asset and submit an owner
forfeit. The engine's `forfeit_recovery_leg_not_atomic` can commit one
chunk while retaining the leg and its pending close. Each row below
starts with fresh market and portfolio accounts.

| Failing position | Gross debt | Insurance used | First chunk | Unpaid |
| ---: | ---: | ---: | ---: | ---: |
| −450,000,000 | 131,350,000 | 1,400,000 | 129,949,999 | 1 |
| −450,000,000 | 131,350,000 | 1,400,000 | 80,000,000 | 49,950,000 |
| +800,000,000 | 14,400,000 | 2,450,001 | 500,000 | 11,449,999 |

The three amounts on the right sum to gross debt. The signed PnL
equals the negative unpaid balance. The counterparty domain receives
one barrier and the market gains one blocker. Its loss index multiplied
by the position weight, plus dust, equals the first chunk times 10²¹.
The other portfolio and token vault remain unchanged.

Crank (5, zero observations) rejects at the booking slot and at the
deadline, even with a future slot hint. The next authenticated slot
commits recovery flag 1, reason 4 and mode 2. Only those bytes and the
market clock change. A replay leaves the market unchanged. Resolution
and payout both reject in this state. In particular,
`resolve_market_not_atomic` returns `LockActive` in recovery. A
transaction combining expiry with that failed resolution rolls back
the entire transition. This path establishes entry into recovery.
It leaves the claim outstanding and does not establish a way to resume
trading or distribute the remaining assets.

## Evidence and limits

Run `python -I tests/check_cycle_recovery.py build --reference-only`
to capture the pinned Rust transcript, or omit `--reference-only` for
live differential testing. Without `build`, the test checks the combined
Rootbit program against the recorded digest. All three modes yielded
95 commits and 85 rollbacks with SHA-256
`3a0a6a80f0c386c43609225688a1438946b3efbb11a897f5babc6f9be01b7145`.
The transcript includes account images by hash, signed messages, fees,
errors and ordered inner instructions. Compute units are excluded.

Six separate controls distinguish the cold asset admin at offset 368
from the backing and oracle roles and from a neighboring asset.
Freshly initialized roles can share a key, which hid a wrong offset
in an earlier implementation. Nine additional Rootbit controls alter
the unpaid balance, loss index or barrier and require rejection.
All modified copies are discarded outside the recorded histories.

The solvent path covers manual, unchanged marks without prior claims
or funding. The insolvency path covers one matched pair with consumed
principal, a freshly refreshed debt, no funding or older liens, and a
positive remainder after one chunk. Other lifecycle commands,
concurrent debts, further chunk processing and creditor exits after
recovery remain outside this profile. The historical distress profile
continues to test its constructed ledgers separately.
