# Deposit and Withdraw CU attribution

## Pre-registered behavior

C07/C08 experimental evidence. Hold the program identity, signed transaction,
fees, state, caller privileges, slot and CPI inputs fixed. Compare the pinned
unmodified release, the C13 pair, the checked pair and the integrated program.
Only aggregate successful executions whose observed outcome matches exactly.
Keep errors, resource aborts and mismatches visible. Never remove validation
code to improve a number.

1. Build histories by sending public instructions to the pinned reference.
   Compare zero, nonzero, active and closed positions, price/fee ranges and
   capacities. Include both transaction budgets. Isolate the same SPL inner
   transfer. Record caller work before and after that invocation.
2. Follow actual Rust source through the wrapper, account decoding, risk
   engine, repeated validation and CPI. Build a diagnostic release in a
   disposable directory, adding metering calls only. Verify observed results
   against the release, measure instrumentation overhead, keep instrumented
   numbers out of headline comparisons.
3. Probe the effect of changing memory, PDA, syscall and instruction pricing
   independently in fresh VMs. Confirm vanilla costs before perturbing.
   Compare Rootbit with and without general region sharing if supported.
4. Inspect an unrelated implementation as a control where practical. Keep
   behavioral gaps, sampling bias, code-generation changes, fixed fixtures
   and unavailable cases explicit.

A speed ratio for a program pair does not measure a language-wide advantage.
The desired result is an explanation of specific workloads and a list of
checks required before promoting evidence.

## Findings

The revised integrated ELF uses fewer CU on the matched transfers here.
A large fraction comes from how the port expresses validation. Rust checks
the whole portfolio again after a nonzero write. The Rootbit source
rechecks selected postconditions. Both the Rust wrapper and the Rootbit
port use direct account views. This is not an isolated test of Rust versus
the Rootbit compiler. Review [validation coverage](CONTRACT.md) before
using these costs. Earlier code accepted invalid synthetic fixtures,
including invalid SPL option fields. The stricter program still differs on
deliberately inconsistent aggregate state. No universal coverage claim.

[Receipts](ATTRIBUTION_receipts.csv) cover 200 ordinary transactions plus
22 budget controls. Every history starts with the reference InitMarket
on LiteSVM. The ordinary group has capacities 1, 2 and 5, trade fees 0 or
30 bps, and snapshots after two users fund, insure, open and close positions,
and resolve. Each tag runs once at zero and once at seven units per snapshot.
All 200 match, with 150 successes and 50 rejections. The table below sums
the accepted default-budget rows only. The proportions are workload choices,
not observed production traffic.

| Operation | Matched successes | Rust CU | Integrated CU | Reduction from Rust |
|---|---:|---:|---:|---:|
| Deposit 7 | 44 | 2,064,084 | 763,226 | 63.02% |
| Withdraw 7 | 18 | 656,658 | 291,144 | 55.66% |
| Deposit 0 | 44 | 1,243,132 | 677,854 | 45.47% |
| Withdraw 0 | 44 | 629,684 | 484,484 | 23.06% |

Withdraw rejects active positions, so the nonzero groups have different
workload mixes. Comparing the two percentages against each other would be
misleading. The additional 22 rows include 14 matching successes, four
matching aborts and four differences at the default budget. Results are
218/222 strict overall, including 164 successes and 54 rejections.
Do not add these to other suites. These rows overlap.

### Where the work occurs

Inspect two slots after insurance, no positions open, trade fee zero,
amount seven, no explicit ComputeBudget instruction. Account bytes, exact
outcome, fee, signed transaction and raw inner instructions all match
within each pair. Logs provide the inner program's meter at entry and its
own consumption. The caller's invocation charge and account translation
before the child starts are included in the first column.

| Transaction | Before SPL | SPL itself | After SPL | Total |
|---|---:|---:|---:|---:|
| Deposit Rust | 35,342 | 76 | 433 | 35,851 |
| Deposit integrated | 15,616 | 76 | 3 | 15,695 |
| Withdraw Rust | 35,916 | 76 | 485 | 36,477 |
| Withdraw integrated | 16,095 | 76 | 3 | 16,174 |

The 76 CU inner amount holds for all 62 ordinary nonzero successes in this VM.
It is not a prediction of deployed SPL costs. [One-at-a-time pricing
probes](ATTRIBUTION_sensitivity.csv) also find equal slopes for address
derivation (4), sysvar (1), CPI invocation (1) and generic syscall base
cost (0). Raising the memory operation base price by 1 or 2 CU changes
Rust by 93 or 186 CU on Deposit, 94 or 188 on Withdraw. The integrated
variant is unchanged. These are local sensitivities, not counts of all
memory reads or proof that every PDA is checked. Default prices and
outcomes are restored for the main comparison.

### Metered source regions

[Diagnostic runs](ATTRIBUTION_regions.csv) measure the Rust wrapper and
engine with added compute log calls, and the same checked Rootbit sources
as individual entrypoints. This keeps cross-route outlining out of the
probe. The last row below accounts for the difference between the single
entrypoint and the integrated ELF. Regions combine nearby instructions,
so only the totals are exact uninstrumented costs.

| Region in execution order | Rust D | RB D | Rust W | RB W |
|---|---:|---:|---:|---:|
| Entry, dispatch, account checks | 1,509 | 292 | 1,708 | 305 |
| Config and mode | 698 | 681 | 706 | 681 |
| Token checks, PDAs, balances | 7,101 | 6,559 | 7,153 | 6,575 |
| Mutable views, storage, compaction | 4,258 | 3,355 | 4,258 | 3,362 |
| First portfolio check, scalar and identity | 517 | 257 | 517 | 257 |
| First check, source domains and sum | 4,114 | 16 | 4,114 | 16 |
| First check, receipts | 307 | 37 | 307 | 37 |
| First check, positions | 3,809 | 2,137 | 3,809 | 2,137 |
| First check, remaining guards | 10 | 77 | 8 | 77 |
| Arithmetic and writes | 1,138 | 135 | 1,430 | 544 |
| Full portfolio recheck | 8,741 | 0 | 8,739 | 0 |
| Market shape | 1,305 | 710 | 1,308 | 710 |
| Transfer construction, CPI, return | 2,344 | 1,098 | 2,415 | 1,107 |
| Difference after probe correction | 0 | -1 | 5 | -1 |
| Single-route to integrated difference | 0 | 342 | 0 | 367 |
| **Observed total** | **35,851** | **15,695** | **36,477** | **16,174** |

Three mechanisms explain much of this result.

* The upstream entrypoint adapts account views to legacy AccountInfo
  objects in v16_program.rs 12529-12588. This is the default Anchor v2
  feature and a program-specific adapter. The entry difference includes
  dispatch, layout and permission checks. It cannot be attributed to
  Anchor alone.
* Both paths prepare portfolio data. Rust then scans the full 32-slot
  source array for shape and again for the claim sum (engine v16.rs
  4073-4074, 4147 onward). Rootbit's prepare.inc has already inspected and
  compacted the 32 records. Its views.inc loops over occupied records and
  accumulates the sum during that traversal. Here there are zero occupied
  records. The first validation's domain difference is 4,098 CU. Do not
  extrapolate that difference to densely populated portfolios.
* Engine v16.rs 15354, 15383 and 14921, 14979 call validate_with_market
  before and after nonzero transfers. The post-write call consumes about
  43% of the observed gap here. This is work the Rust implementation does.
  The counterfactual cost to add a second pass in Rootbit is smaller.
  These two contributions cannot be added. Zero Withdraw returns before
  the first validation (14918), while zero Deposit returns after it (15355).
  This explains the much smaller gain on zero Withdraw.

With one then two open positions, Deposit changes from 35,851 to 43,947
and 52,051 CU in Rust. Integrated costs rise from 15,695 to 16,805 and
18,003. The observed first Rust position scan rises from 3,809 to 7,857
and 11,909, and the second pass repeats that increment. The Rootbit
single-route scan rises from 2,137 to 3,232 and 4,415. The data supports
fewer redundant passes as an explanation for these inputs. It does not
prove that a second pass is unnecessary for arbitrary valid market states.

### Controlled comparisons

[Controls](ATTRIBUTION_controls.csv) hold source or behavior fixed as
specified and isolate aspects of implementation. The measured totals use
the same two-slot snapshot and amount seven.

| Variant | Deposit | Withdraw |
|---|---:|---:|
| Rust release | 35,851 | 36,477 |
| C13 pair before corrections | 15,359 | 15,654 |
| Revised pair without region sharing | 15,354 | 15,810 |
| Revised pair with sharing | 15,664 | 16,140 |
| Integrated nine operations | 15,695 | 16,174 |
| Revised single route | 15,353 | 15,807 |
| Single route with compiler optimize=False | 17,004 | 17,508 |
| Single route with second portfolio check | 17,872 | 18,324 |

The corrected pair costs 305 and 486 more CU than C13. Consolidating code
reduces the revised pair from 283,688 to 176,848 bytes and adds 310 and
330 CU here. The integrated routes add another 31 and 34 CU. The single
route optimizer switch saves 1,651 and 1,701 CU. It leaves mandatory
lowering and some normalization active.

The counterfactual repeats the exact identity, views and receipt code
after writes, before the market-shape checks and CPI. No guards were
removed. The same checked arithmetic and explicit token-flow postconditions
remain. Deposit needs a second lexical scope for its original validation
and uses an always true tag guard. Its small overhead is included. This
probe adds 2,519 and 2,517 CU in the selected state. It is a second pass
in the port's algorithm, not the exact Rust algorithm.

[Repeated check results](ATTRIBUTION_duplicate.csv) retain all 678 contract
controls. Both variants behave identically to each other in all 678. They
each match 669 reference observations and differ on the same nine synthetic
aggregate states. Among the nonzero successful matches, adding the second
pass costs 2,515-4,797 CU (44 deposits) and 2,513-4,374 CU (32 withdrawals).
This is finite evidence. Both variants could omit the same rule.

### Budget differences

Using an explicit 1,400,000 CU message for **both** programs, the five
higher-cost configurations below were initialized by the original public
instructions. The control row uses the original baseline configuration
under the same explicit limit. Each success includes 150 CU for the
budget instruction.

| Configuration | Rust Deposit | Integrated Deposit | Rust Withdraw | Integrated Withdraw |
|---|---:|---:|---:|---:|
| Ordinary insured | 36,001 | 15,845 | 36,627 | 16,324 |
| Span 29 | 94,384 | 49,463 | 95,010 | 49,942 |
| Span 109 | 229,727 | 139,023 | 230,353 | 139,502 |
| Span 139 | 285,913 | 176,963 | 286,539 | 177,442 |
| Span 189 | 368,413 | 231,263 | 369,039 | 231,742 |
| Span 699 | 1,250,029 | 817,283 | 1,250,655 | 817,762 |

At span 109, the extra cost over the ordinary insured setup is 193,726
for Rust and 123,178 for Rootbit. For both tags the metered configuration
region accounts for the entire change. The same isolation holds for the
other four spans. The engine calls validate_exact_solvency_envelope
(v16.rs 3330 onward). The ordinary inputs qualify for its fast return.
The nonzero liquidation rate triggers an interval walk. Rust uses checked
wide operations including U256 in the setup. Rootbit uses guarded narrow
factors, u128 intermediates and a packed traversal. The probes identify
the expensive region but cannot isolate individual arithmetic operations
from traversal or lowering. In the single-route span 109 Deposit control,
disabling optional optimization increases consumption by 29,635 CU.
The optimizer does not account for the entire 90,704 CU integrated gap.

At 200,000 CU the original aborts in spans 109 and 139 while Rootbit commits.
Keep all four mismatches. These are operating limits, not successful paired
measurements. Spans 949 and 1179 were excluded from this public-history
study because the original initialization exhausted the budget. They remain
in the separate synthetic edge suite. A capacity-16 initialization trial
using the ordinary configuration returned custom 14 upstream. No result
here covers that capacity.

### Independent control

An independent rerun of the existing pool comparison with the same v4
toolchain passed eight expected cases per implementation. The four successful
operations consumed 23,271 CU in the Rootbit bundle, 42,397 in the Rust
implementation and 42,855 in Anchor. Four rejections checked expected CPI
counts and rollback. This harness compares expected balances and operations,
not every account byte. It cannot validate the Percolator-specific conclusions.
The pool comparison ran in the original language workspace. Its harness
and results are outside the scope of this repository. The transfer study
below does not depend on them.

### Reproduce and interpret the probes

Run from the repository root with Python 3.13 and the dependencies in
[requirements.txt](../requirements.txt). Use the compiler checkout in
[the setup instructions](../README.md). The runner looks in `../rootbit`
by default. Set `ROOTBIT_HOME` to the checkout directory if it lives
elsewhere. Use a working directory named `ARTIFACTS` or replace that
name consistently below. Place the uninstrumented wrapper release at
`ARTIFACTS/v16-sbf/percolator_prog.so`. Verify its SHA-256 against the
`rust` row of [the ELF manifest](ATTRIBUTION_hashes.csv).

Build the nine-operation ELF and run [the attribution driver](../tests/check_v16_attribution.py)
without any historical or instrumented binary. Keep the artifact directory
as the first argument, since the reference loader reads it during import.

```sh
python -I tests/check_v16_integrated.py ARTIFACTS --build-only
python -I tests/check_v16_attribution.py ARTIFACTS ARTIFACTS/integrated-fe241167255b/percolator_rootbit.so --expected-integrated fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f
```

The driver writes receipts, pricing sensitivities and hashes to
`ARTIFACTS/attribution-fe241167255b/`. Its strict exit status is **1**
for these inputs. Four default-budget outcomes disagree in the receipts.
A traceback, a different set of disagreements or a missing CSV requires
investigation. The digest argument pins the recorded experiment.

To also measure regions, controls and repeated checks, use the W and E
commits in [the contract matrix](CONTRACT.md) as `WRAPPER_CHECKOUT` and
`ENGINE_CHECKOUT`. Replace those names with the actual checkout paths.
Use platform tools v1.52 with `rust/bin` first on PATH and RUSTC set to
its rustc. Install the locked release dependencies ahead of time. The
[diagnostic builder](../tests/check_v16_attribution_rust.py) works offline
with a fresh `ARTIFACTS/attribution-rust/` directory. It adds the existing
solana-program 1.18.26 dependency to a disposable engine copy to call
sol_log_compute_units. Keep the original release unchanged. Do not
distribute generated build keys or deploy a diagnostic binary.

```sh
python -I tests/check_v16_attribution_rust.py ARTIFACTS WRAPPER_CHECKOUT ENGINE_CHECKOUT
python -I tests/check_v16_attribution.py ARTIFACTS ARTIFACTS/integrated-fe241167255b/percolator_rootbit.so --probe ARTIFACTS/attribution-rust/sbf/percolator_prog.so --expected-integrated fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f
```

This run writes all six CSVs and also checks the 678 synthetic controls.
The same nine aggregate-state differences occur in both single-route
variants. These diagnostics retain the strict exit status of **1**.

**C13 is an optional historical control.** It predates the corrections
in [the contract matrix](CONTRACT.md). This repository does not distribute
its ELF or provide a way to rebuild it from the revised sources. If you
already hold that exact archive, append `--c13 FROZEN_C13_ELF` to the
attribution driver with its path. The driver checks the digest in the
manifest before execution. Without it, omit the `c13` and `c13_equal`
columns of [the archived receipts](ATTRIBUTION_receipts.csv) and the
`c13` row of the ELF manifest when comparing files. All other cells and
the main Rust versus integrated comparison remain reproducible without
C13. The historical cost of the corrections cannot be independently
remeasured from this checkout alone.

The Rust observed release has 29 metering calls per successful nonzero
transfer. Consecutive calls measure 101 CU each. Rootbit measures the same
checked source one route at a time. Twelve markers each include a register
restore, estimated at 102 CU total per marker. A control removes markers
and requires byte identity with an independent build from unmarked source.
All 36 profiled executions matched their uninstrumented receipts. After
subtracting overhead, remaining aggregate differences range from -1 to
+5 CU. A small total residual cannot rule out offsetting changes inside
individual regions. No instrumentation is present in the measured releases.

Initial diagnostics hit four issues. A loose source prefix selected two
close checks, named error mappings needed normalization through the ordinary
dispatch builder, duplicate declarations needed separate lexical scopes,
and the VM's alternate pricing object initially changed the default limit
to 1,400,000. The runner now checks marker order, compiles each variant
through dispatch, scopes repeated checks and sets the original 200,000
limit in the alternate pricing runs. Two independent price increments
must yield proportional changes, preserving all compared effects.
