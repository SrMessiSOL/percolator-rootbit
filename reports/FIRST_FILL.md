# Isolated opening fill

## Contract before source

Exercise a real tag 6 write with the existing Rust wire layout. Scope the first opening trade to one newly initialized, one-asset, live manual market and two empty, separately funded portfolios. Trusted preconditions are canonical accounts produced by setup without intervening mutations, no other positions, no outstanding liens, zero market and funding epochs and a fixed clock. Reject unsupported profiles. This is an offline experimental slice, never a general dispatcher.

Validate both signer bindings, supplied price, signed size and fee. Derive the accepted price from the engine effective price in manual mode. Charge both sides the larger of base and requested bps after ceiling notional, with ceiling fee rounding. Require post-fee capital to meet floor-adjusted initial margin. Write opposite first legs, open interest, loss weights, insurance allocations, capital totals, blocker count and health certificates. Require byte equality against the pinned Rust ELF, including unchanged bytes. Rejected transactions must preserve state except for the payer fee.

Use checked signed inputs, packed records, explicit domain guards and a shared ceiling function. Keep the compiler frozen and compare an independent non-trading billing program. Reference decisions are in wrapper v16_program.rs 5790–5948, 6202–6242, 11542–11594 and engine v16.rs 12725–12769, 13807–13956, 14311–14349, 16354–16405.

## What executes

The [new handler](../src/first_fill_v16.root) processes the original signed size and full instruction bytes. Both signers must match the two separate destination accounts. The price reported on the wire is range-checked, while the effective market price drives the manual-mode fee. Magnitude is bounded before multiplication. The language has checked 128-bit arithmetic, signed account fields and packed records. The existing `ceil_charge` function computes fee notional and commission in two steps. Fresh-leg guards check all sixteen slots on each side, including the nonzero ADL factor. Canonical empty source domains, certificates and matcher storage are required. The final margin gates follow writes, so the negative margin cases exercise runtime rollback.

The [driver](../tests/check_first_fill.py) builds four separate Rootbit images. They initialize the one-slot market, open two portfolios, fund them and optionally top up insurance, then execute a single opening fill. The second path runs the pinned Rust program throughout. Each transaction starts in a fresh LiteSVM instance with the previous tracked accounts including the fee payer. Before trading, every setup step must agree on transaction bytes, accounts, fee, status and CPI. The thirteen alternative trade inputs per fixture branch from the same fresh funded pair. They are independent initial fills, never thirteen consecutive trades.

## Evidence and limits

The isolated tag 6 ELF measures 114,696 bytes with SHA-256 `98f2a7349ac632532d51faa281980428c4388d3104a6b098ae2704c4e2e49133` on the frozen compiler from [InitPortfolio](INIT.md). The first probe used Rust setup to map physical fields. The recorded run replaces that setup on the candidate side with actual Rootbit transactions. No account snapshots or precomputed output bytes enter the candidate.

* 39 paired transactions across effective prices 1,000,000, 1,234,567 and 917 matched. Eighteen committed and 21 rejected. Both directions, different reported prices, mixed fee floors, differing deposits, empty insurance, nonzero insurance and ceiling rounding are covered. Errors include zero size, minimum signed integer, invalid price, excessive fee and insufficient margin.
* Fifteen further tests removed each required signature or write privilege individually. The same rejection and rollback occurred on both sides. The Rust host checker revalidated six candidate openings and 36 candidate post-trade portfolio/market pairs. An [independent invoice program](../src/invoice_rounding.root) passed three double-rounding tests using the same arithmetic function.
* **Three valid second fills failed in the candidate** with custom 14 and succeeded in Rust. A position resize needs settlement and recertification against preexisting risk. These controls prevent interpreting the first-fill path as a complete trading engine.

All comparisons use a 1,400,000 CU limit. The candidate assumes trusted untouched setup, zero epochs, slot zero, full margin settings and a single manual slot with no backing policies. The guards do not establish every market invariant on independently supplied bytes. Existing positions, multiple assets, dynamic marks, external oracles, source claims, locked markets, advanced fee policies, CPI trades and generalized health refresh are outside this experiment. The more limited contract prevents a fair performance comparison. Keep the integrated count at nine selectors. Never deploy this isolated experiment.

## Reproduce

Use the pinned setup and host validator from [InitPortfolio](INIT.md) and the one-slot constructor from [InitMarket](INIT_MARKET.md).

~~~sh
python -B -I tests/check_first_fill.py build --validator build/validate_initialization
~~~

On Windows use the .exe validator suffix. The driver writes `build/first-fill.csv` for the 39 trade cases and checks permissions and the second-fill limits separately. Add `--strict` for a nonzero exit on the known second-fill differences. Without the validator the host checks are skipped and reported.
