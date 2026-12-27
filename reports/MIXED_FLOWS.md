# Opposite flows in one two-leg observation

This report covers the first refresh. See [subsequent liquidations](MIXED_FOLLOWUP.md)
for the continuations now exercised on the same handler.

## Observable contract

Open two matched positions on authenticated marks at 1,000,000. A single
two-observation crank must apply opposite price moves to the same target
and retain the original physical leg order, even if the hints are reversed.
Keep custody, the other portfolio and all unrelated books unchanged. An
invalid observation after a successful refresh must roll back the entire
transaction except for fees.

The order matters to the pinned engine. A loss first consumes principal
and backs its own domain. A subsequent gain creates a claim in the other
domain. Until that domain has backing, the claim adds nothing to equity.
With the gain first, its unsupported claim is extinguished by the later
loss. Preserve the two changes to the claim domain's epoch even though
its final balance is zero. Never subtract nominal gains from total losses
before evaluating the individual legs.

Also publish both marks in the opening slot and crank one slot later
with a price movement cap. Require real nonzero funding in both directions.
Check the signed funding and price accumulators, independently rounded
payments and receipts, the adverse lag charged in margin, and the funding
revision on both certificates. A newer mark cannot accrue funding for time
before publication. Keep the existing flat, two-loss, peer and liquidation
transcripts unchanged.

## Design

Use checked integer operations, the existing two-leg loop and typed book,
ledger and source views in the same tag 5 layout. The economic rules belong
in the program. Neither syntax nor compiler behavior should depend on these
histories. Compare complete signed receipts against the pinned Rust image
and check the accounting independently from input quantities and prices.

## Results

The [replay](../tests/check_mixed_flows.py) starts 12 histories from
empty addresses. The integrated program matches the pinned Rust image
on 74 commits and 36 rollbacks. The SHA-256 of the 110 signed receipts is
`e1ece1885a5dd1e6b5ab3d5c9eabdb34617503ef4a95958d4d349d6c5e79d8f8`.
Separate local controls reject 48 changes to a prior payment, a leg's
funding accumulator, the global funding epoch or the second book.
The 120 [previous active cases](MULTI_LIVE.md) and 192 earlier external
and paired observations retain their receipt digests.

| Same two trades, different opening order | Principal debited | Outstanding claim | Equity added | Risk epoch |
|---|---:|---:|---:|---:|
| Loss before gain | 20,000,000 | 40,000,000 | 0 | 2 |
| Gain before loss | 20,000,000 | 0 | 0 | 3 |

The two directions of funding can affect one side or different sides.
One short and one long pay 2,000 and receive 2,250 atoms in total.
Their first leg loses 2,247,750 atoms after funding and their second
earns 1,998,000. With the unbacked claim excluded, equity is 496,477,250.
The adverse gap contributes 110,250,000 to a requirement of 539,500,000,
leaving a deficit of 43,022,750. The two epochs also advance when the
upward rate rounds to a zero payment but the downward rate rounds to
one price unit. Republishing either mark in the observation slot removes
funding for that leg alone.

The first implementation exceeded 32,000 instruction slots in plain
mode. The [handler](../src/multi_live_v16.root) now sums exact scaled
amounts already computed for individual credit records, reuses signed
price changes and widens the funding product after a checked u64
multiplication. The price bound of 2,000,000 and rate cap of 10,000 ppb
keep the absolute funding change at most 20 price units and the scaled
product at most 20 × 10^15. No compiler exception was needed.

| Standalone handler | ELF bytes | Typed dynamic assignments | Word sites |
|---|---:|---:|---:|
| Plain | 248,072 | 52 | 82 |
| Optimized | 216,536 | 52 | 82 |

## Scope and reproduction

The added path covers the first mixed refresh only. It inherits the
fresh two-leg quantity, margin and collateral limits of the original
profile. Zero funding uses unclipped moves and current marks. With a
nonzero rate cap, both moves must be clipped, and each eligible prior
mark must reach the rate cap. The two legs must have opposite net signs.
The existing peer and liquidation paths still require two adverse moves
without funding. Follow-up servicing of mixed claims or a newly
distressed mixed portfolio remains open.

With the [economic program environment](ECONOMIC_CYCLE.md#reproduce),
run `python -I tests/check_mixed_flows.py` for the recorded digest or
`python -I tests/check_mixed_flows.py build` for a live comparison with
the pinned reference. Add `--reference-only` to the latter to regenerate
the digest from Rust alone.
