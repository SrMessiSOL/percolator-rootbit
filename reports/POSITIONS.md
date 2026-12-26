# Matched positions in a V16 manual market

## Contract before implementation

Retain the exact tag 6 ABI, two funded portfolios with opposite exposures,
fixed clock, constant manual marks, zero funding and the canonical initialization
conditions of [multi-slot opening](MULTISLOT.md). Each signed trade adds its
quantity to A and subtracts it from B. Locate the position by asset and market
ID in the portfolio. Never use an asset index as a portfolio index.

A portfolio must contain at least the 9,419-byte V16 prefix. The initializer
may clear a longer account. A trade must consume only the prefix, preserve
every byte beyond it and keep the full account length. Test an extra byte on
either side and distinct trailing data on both sides. Keep these cases
separate from the original transcript.

* Increasing and reducing preserve the physical leg. Recompute exposure from
  the final signed quantity. Charge fees on the absolute **change** at the
  effective mark. Round each step independently. Recompute risk on the absolute
  **remaining** quantity, including per-leg floors. Check both final margins.
* A zero result clears the two legs to their initialized representation,
  removes both blockers and the corresponding bits, and releases the slot's
  open interest. Keep prior fees. Other legs must stay at their old offsets.
  The final close retains valid, empty health certificates. Subsequent trades
  must find the first free leg, even with several holes.
* Check crossing zero separately. Compare the reference's placement when a
  lower hole already exists before choosing how to reattach the flipped pair.
  Keep the full change as one fee-bearing execution.
* Exercise both signs, asymmetrical funding, rounding, bounds, invalid inputs,
  missing privileges, post-close reuse, and late failure after successful
  instructions. Compare complete signed transactions, fees, accounts, error
  codes and inner calls with Rust. Treat CU separately. Validate successful
  states with a second byte model and the pinned Rust host validator.
* Keep the original experiment reproducible. Require the new image to replay
  the opening transcript too. Exercise sparse indexing and reuse in an
  independent non-financial program. Change the language only if the checked
  source cannot express the required operations generally.

The target expression is a bounded scan over checked record views, a signed
addition, and one replacement of the affected exposure in each risk total.
Prove the old totals from the paired legs before replacing any contribution.
A transaction failure must roll back every account change except the payer fee.
This experiment does not extend to changing prices, other counterparties,
settlement, or production deployments.

## Implementation and evidence

The [position handler](../src/position_trade_v16.root) uses the existing
market guards and [paired leg scan](../src/position_pair.inc). With the
previous compiler (9f8ae88), reading a signed member in a record failed
with `expected unsigned member`. A control using unsigned 128-bit words
and explicit two's-complement conversion handled a ten-trade sequence.
It required manual sign handling in both the scan and the update.
[Rootbit 4d04a78](https://github.com/SrMessiSOL/rootbit/blob/4d04a7848afe53b53f95217ae1a3a04452de0ff0/scale/SIGNED_RECORDS.md)
allows the same quantity to be declared as i128 in fixed and variable
regions. Independent sensor calibration tests exercise the full signed
range. No protocol-specific compiler logic is involved. The initial signed
build at 8728b2d cost 648 additional bytes compared with the unsigned
control. Its typed entry compiled without falling back to legacy lowering.

A close keeps the other physical indices intact. A direction reversal
reattaches at the lowest free index after releasing the old one. Starting
from three legs on assets 2, 0, 1, closing asset 2 takes the bitmap from
7 to 6. Resizing asset 1 retains 6. Reversing it takes the bitmap to 3.
This separates the market slot, the stored leg index and the free slot.
The aggregate risk update subtracts the old leg before adding the new
one. A separate Python model rebuilds all 16 legs and all three risk
totals from scratch. The external Rust validator now recalculates each
post-trade certificate and checks that refreshing changes no account byte.

Commission collection is capped separately by the capital available to
each trader. The sign of the **trade** selects who pays into each side.
In a 50% initial-margin fixture with 60,000 and 200,000 available, closing
100,000 units at the maximum fee collects 60,000 and 100,000. A partial
reduction of 20,001 passes with 39,999 left. One more unit fails the final
margin check. Both directions are covered. The trade size and the resulting
position are separately bounded at 10^14. Exceeding the former returns
custom 14. Exceeding only the latter returns custom 18.

### Results

The reviewed twelve-selector build uses `--positions --rust-transfers` and
[Rootbit 80dc917](https://github.com/SrMessiSOL/rootbit/commit/80dc9171bcb5b9458848ef69276fa6fd2d1fc605).
Its ELF is 747,032 bytes with SHA-256
`86e825c827376dfd689518dc1a208bcb1401b69bc9e1d0804e906e9deee72fd0`.
The Rust-only transcript has SHA-256
`a0353d3707d3504aa6a96d31db830cb46edb6d711eda46eb0a69ac0c28cb7baa`.
At 1,400,000 CU, [the suite](../tests/check_positions.py) matched all 373
observations, including 346 successes and 27 expected rejections.

| Observations | Count |
|---|---:|
| Setup | 37 |
| Single openings | 88 |
| Increases | 49 |
| Partial reductions | 49 |
| Closes | 86 |
| Reversals | 35 |
| Invalid data, permissions, margin and size rejections | 25 |
| Combined transactions, two committed and two rolled back | 4 |

At 8728b2d a 9,420-byte portfolio on either side passed setup and failed
the first trade with custom 6. Rust accepted it. Declaring both accounts
as prefixes uses the existing minimum-length check. The original
opening-only control remains unchanged. A separate 21-case comparison
covers one extra byte on either side and asymmetric 7- and 257-byte
extensions. It includes initialization, nonzero trailing markers, position
changes, setup plus a trade and a late rollback. The Rust-only digest is
`1d5e303a2bd8aa69b4da814f6096e5c1e51e89036c70c279227e2441d6e2ec71`.

The local host checked 74 initialization and 618 post-trade portfolio
images for the original workload, plus 6 and 24 for extended accounts.
These are per-account checks on the same observations. The CI rebuilds
the image, verifies both Rust digests, repeats the 533 original opening
cases and replays the mixed and budget controls.
Live comparison against the upstream ELF and the host validator are
separate local runs.

| One signed transaction | Bytes | Rust CU | Rootbit CU |
|---|---:|---:|---:|
| Setup, open, increase, reduce, close | 1,143 | 610,768 | 180,487 |
| Same sequence and reopen on another asset | 1,186 | 701,665 | 201,260 |

Both transactions include two deposits and insurance. A bad index or
insufficient margin at the last instruction instead restored all accounts
except the transaction fee. Costs are specific to these sequences.
For the original setup with three distinct openings, this more general
handler costs 164,010 CU versus 149,998 in the opening-only image.

All 39 historical first fills and the three previously rejected second
fills matched. The earlier opening-only build still reproduces its hash.
The [independent lighting program](../tests/check_slot_reuse.py) exercised
97 commits and 27 rollbacks, including every four-slot occupancy pattern.
The 13 historical report digests reproduced 5,442 of 5,450 matches. The
eight budget-boundary differences remain, including ambiguous VM errors.
Do not infer strict equivalence from a passing replay. The duplicate
portfolio error mapping and compound initializer errors also remain open.

### Reproduction

Use Python 3.13, solders 0.29.0 and set ROOTBIT_HOME to the pinned checkout
above. The first two commands require no Rust executable. For a fresh
comparison use the [reference setup](INTEGRATION.md) and rebuild the
[host validator](../tests/validate_initialization.rs) against the pinned
upstream library as in [the joined experiment](JOINED.md).

~~~sh
python -I tests/check_slot_reuse.py
python -I tests/check_positions.py
python -I tests/check_positions.py build --reference-only
python -I tests/check_positions.py build --validator build/validate_initialization
python -I tests/check_joined.py build --positions --validator build/validate_initialization
python -I tests/check_v16_integrated.py build --positions --rust-transfers
python -I -S tests/check_reports.py build/integrated-86e825c82737 --joined
~~~

Add `--strict` to the joined replay to fail on the known duplicate portfolio
difference. Both programs roll back, but Rust returns custom 9 and the
candidate returns custom 2. The earlier strict driver missed this mismatch.
The integrated run intentionally reports failure for the eight historical
differences. Run the report comparison separately. No real accounts or
funds are involved. The fixed-clock, constant-mark assumptions exclude
realized PnL after price changes, funding, liquidations and general
counterparty settlement. Keep the guarded baseline as the default.
