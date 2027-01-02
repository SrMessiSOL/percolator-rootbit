# Independent checks of Core history promises

> Historical record for the 54c7ebe ABI. Reproduce these numbers and limits
> from [84c1302](https://github.com/SrMessiSOL/percolator-rootbit/tree/84c1302d6ece68b27dcb60697a200261ab083746).
> See [current scope, commands and verification evidence](REFERENCE.md) for 521fd3c.

Scope: the pinned Lean Core revision
[54c7ebe](https://github.com/aeyakovenko/percolator-lean/tree/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd).
Keep the existing compiler pin, executable digest, 23 selectors and old
comparison baselines unchanged. No application instructions or compiler
optimizations are added.

## Behavior before implementation

| Selected promise | What the observer checks |
|---|---|
| VaultUsable | The DEX and its classic token vault agree on mint and address; vault is initialized, self-authorized, non-native, with no delegate or close authority. |
| VaultCovers | The sum of recorded paid money across all enumerated portfolios and markets does not exceed the vault's base units. |
| SumsExact | Header margin totals equal the sums of occupied places; empty or flat places carry no margin. |
| Selected Sane predicates | Empty places are zero, market references and IDs agree, market IDs are unique per portfolio, side and raw units agree, and the market counters cover the sum of its positions. Also check selected market and lending bounds. |

Sources: upstream [Records](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Records.lean),
[Accounts](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Audit/Accounts.lean),
[Positions](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Audit/Positions.lean)
and [Headline](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Audit/Headline.lean).

The independent observer uses Python integers and reads actual account data
after execution, including after intentional rollbacks. It has no compiler
imports and does not predict results using either executable. It is invoked
by the existing [continuous history](economic_path.py), so no additional
signed transactions are required. The existing pinned three-bank replay
also checks the previous Rootbit build. Report snapshot count and peak
markets, portfolios, active places and covered paid money, not a new
transaction count. Pure arithmetic negative controls independently check
that the coverage and margin predicates are not vacuous.

For this closed-world fixture let each enumerated record have a
nonnegative paid-money amount. If their entire sum is at most the vault
balance, any subset without repeated keys also has sum at most the vault
balance. This is an arithmetic implication, not a proof that all executions
satisfy its premise. Unpaid gains and borrowed insurance are not counted as
additional paid money.

## Reproduce

Run the unchanged [integrated CI replay](INTEGRATED.md#reproduce).
The observer runs on the same 84 signed transactions for each image.
The existing byte-hash checks, semantic differential, per-transaction costs
and rollback checks remain required. Without a baseline, the expected count
is 168 snapshots; with the previous Rootbit build, 252. The signed history
still covers 23 selectors. Neither the count nor this monitor establishes
the full Lean theorem for arbitrary histories.

## Separate resource-budget evidence

In the integrated run, three successful operations from the continuous
history are also replayed from their complete recorded pre-states in fresh
local banks with fixed budgets of 1,000, 10,000 and 200,000 CU. Each budget
uses identical signed messages across the reference, candidate and prior
image. A committed execution must reproduce the original post-state. A
rejection must restore the entire watched state except the payer's fee.
The 200,000 CU control must commit. The observer checks each result.
Report commits, rejections and consumed CU per ceiling separately, whether
or not the builds agree. Do not conflate these new messages with the 84
continuous transactions or claim equivalence at arbitrary budgets.
These controlled histories test resource behavior, not production workloads.

## Remaining review boundary

No universal proof is claimed. The check assumes the complete enumerated
record universe of this fixture, classical SPL Token, a known DEX and mint,
controlled matcher programs and sufficient compute. It does not search
chain state, establish every Sane conjunct, verify arbitrary CPI semantics,
prove admission or liveness, or replace independent production review.
It does not change language syntax or create a protocol-specific compiler.
