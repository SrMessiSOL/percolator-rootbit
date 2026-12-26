# Trading across V16 market slots

## Contract before implementation

Use a single checked Rootbit program for the same signed V16 manual trade
(tag 6) at every configured asset index. Start from the canonical initialized
market, two separately funded empty portfolios, optional insurance and a
fixed clock. Exercise physical capacities 1 through 32, independently choose
one to fourteen configured assets within capacity, and retain the original
one-slot control. Inactive storage is never a tradable instrument. The
slot selected by the trader is distinct from the position in a portfolio.
Check both directions, odd and empty insurance, two levels of fee rounding,
permission failures, zero size, out-of-range indices, and late failure.
Also probe consecutive trades on different assets and a repeated asset.
Report the boundary instead of silently counting unsupported cases as matches.

For each success require signed bytes, fee, status, all account data and
inner calls to match the pinned Rust program in LiteSVM. The chosen asset
gets the exposure and the two fee credits. Existing insurance stays where
it was. Preserve every sibling slot, including allocated inactive ones.
Check opposite legs, IDs, quantities, global capital, insurance conservation,
health certificates and aggregate side budgets independently. Test rollback
after the three token calls in a combined transaction. Compare CU separately.
A passing sample does not establish parity for arbitrary live markets.

## Design and control

The previous integrated image at ed2a7e5 stops all 31 larger allocations
at instruction 7 with custom 5. Removing its capacity guard would still
address the first record and conflate that record's budget with the total.
Use checked views of `tail(market)[index]` for each 1,797-byte record after
the 1,190-byte header. Keep validation of configured count separate from
allocation. Reuse the existing compiler and ordinary bounded iteration.
Keep both older opening experiments reproducible. Test the same language
operations in an unrelated program before considering a compiler change.

A separate Rust probe accepted a sequence starting at 2, then 0, then 1.
It appended each new position to the first free portfolio leg. Extend the
contract to a dense prefix of paired openings on previously unused assets,
including a complete fourteen-leg sequence. Recompute prior position risk,
verify linkage and opposite quantities, retain prior legs byte-for-byte and
charge the new position once. A repeat on an existing asset needs different
settlement logic. Reject that case explicitly and count it separately.
Restrict the experiment to canonical state produced by the same two parties,
manual pricing, no redirect or backing policy, and a fixed clock. No new
compiler primitive is needed for signed quantities within the existing
magnitude bound. Reuse the two physical words of the shared Leg layout.

## Implementation and outcome

The [new handler](../src/multislot_trade_v16.root) uses the existing checked
Rootbit v4 compiler at `9f8ae880af25a4df3b39347ae70e7f4d37033f41`. Its entry
passed typed analysis without fallback. The twelve-selector ELF measures
703,712 bytes, up from 668,832 in the initializer-only experiment.
Its SHA-256 is `8d5aa3b7ed1b093c3004b246d158b3835eac8106f24a8e0b90727488673f93a1`.
The compiler has no knowledge of the dispatch, slot width, or account names.

A trader picks a market record by asset. Each portfolio appends one leg at
the next free index, regardless of the asset index. Opening assets 2, 0, 1
produces bitmaps 1, 3, 7 on both sides. Checking the old single-slot balance
against the selected instrument alone would miscount existing insurance in
asset zero. The new handler sums budgets across configured slots before
charging each portfolio and crediting one fee to each side of the chosen asset.
The [pair checks](../src/trade_pair.inc) recompute the old certificate amounts
from every active leg, require matching market exposures and dense, unique
opposite legs, and check empty space and ADL factors. The duplicate scan is
quadratic in open positions, bounded here by 14. Margin is checked after
writes, so the late rollback tests exercise transaction semantics.

The [differential suite](../tests/check_multislot.py) recorded **533/533**
matching observations at a 1,400,000 CU limit. The Rust-only transcript is
`1d30bcf6ddac096db11ae2c9242d9b8f8fa066112564be204c353618bb5d0dbe`.
The digest includes ordered scenarios, signed transactions, all tracked
pre- and post-state, fees, errors and inner calls. CU is measured separately.

| Observation | Committed | Rejected |
|---|---:|---:|
| Setup across capacities and three sequence fixtures | 35 | 0 |
| Every configured asset for each capacity 1–32 | 357 | 0 |
| Inactive or out-of-range indices | 0 | 82 |
| Consecutive openings in sequences of 14, 3 and 4 | 21 | 0 |
| Invalid trade inputs after an opening | 0 | 18 |
| Missing privileges after an opening | 0 | 15 |
| Setup plus trades in one transaction | 3 | 2 |
| Total | 416 | 117 |

The 357 isolated openings branch from independently funded pairs, with
min(capacity, 14) active slots. All 21 sequence operations carry forward
the previous balances. A separate byte model reconstructed each standalone
opening. The Rust host validator accepted 70 opening and 762 post-trade
portfolio/market pairs. These are validation counts, not extra transactions.

| Setup plus positions | Wire bytes | Rust CU | Rootbit CU |
|---|---:|---:|---:|
| Asset 2 | 1,014 | 256,589 | 113,875 |
| Then asset 0 | 1,057 | 372,597 | 131,393 |
| Then asset 1 | 1,100 | 512,529 | 149,998 |

These are cumulative transactions on a five-slot market with three active
assets, including two deposits and insurance. A bad final index and a
failed final margin test both restored the original accounts except for
the payer fee after three token calls and two earlier trades. Separately,
the fourteenth individual opening on a 32-slot market consumed 42,987 CU
here and 403,666 in Rust. These measurements apply only to this restricted
workload and explicit limit. Execution at a lower limit can differ.

## Controls and remaining gaps

* A separate synthetic price test gave slot 2 its own mark, distinct from
  slot 0 and the reported price. Both programs used a notional of 2,200,004
  and charged 6,601 per side. Ten inconsistent input histories were checked
  for rejection on the candidate alone.
* [Lighting cues](../tests/check_slot_routing.py) exercised the same indexing
  and isolation features in a 5,056-byte unrelated program. Nine transactions
  committed and 29 rolled back across 7, 19 and 6,001 fixtures.
* The [joined test](../tests/check_joined.py) reproduced the old 39 opening
  cases and 15 negative privilege checks. All 31 previously unsupported
  larger setup-plus-trade transactions now matched. The old nine-route
  [manifest](JOINED.csv) still reproduced 5,442/5,450 comparisons and the
  same eight budget differences. All 288 mixed prefixes matched. The Rust
  post-state validator checked 150 commits and 750 altered controls were
  detected by the independent model. These workloads overlap.
* Rust accepted a second fill on a previously opened asset. Rootbit rejected
  it with custom 14. The existing duplicate-portfolio error mapping also
  differs. Resizing, closing, changing marks or epochs, other counterparties,
  nonzero redirect policies, oracles and general settlement need separate
  contracts. Canonical setup is a precondition. This is unaudited local
  research with synthetic accounts. Do not deploy it or use funds.

## Reproduce

Use Python 3.13, solders 0.29.0 and ROOTBIT_HOME set to the compiler above.
The first two commands run without the Rust ELF. For the others follow
[the reference setup](INTEGRATION.md) and [host checks](JOINED.md).
Add the .exe suffix for Windows validators.

~~~sh
python -I tests/check_slot_routing.py
python -I tests/check_multislot.py
python -I tests/check_multislot.py build --reference-only
python -I tests/check_multislot.py build --validator build/validate_initialization
python -I tests/check_joined.py build --multislot --validator build/validate_initialization
python -I tests/check_write_invariants.py build --candidate build/joined-multislot.so --validator build/validate_post
python -I tests/check_v16_integrated.py build --multislot --rust-transfers
python -I -S tests/check_reports.py build/integrated-8d5aa3b7ed1b --joined
~~~

The integrated command fails on the eight historical budget differences.
Run the last command separately to verify that exact historical outcome.
The multi-slot driver's optional --strict mode fails on the resize gap.
