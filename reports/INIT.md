# v16 initialization experiment

## Observable behavior before implementation

Pin the application at 3c9119c60e76457b05ad1c1efda650112adbaa8b, Rootbit at 6bfd0c2aa6021f15dc04c20cab7c206d64678ffb, percolator-prog at da64be639168b496833dd4c701607a94fcb06b6c and percolator at 143e68c4917ed0400a27b952f036a5677047cd84. Work off main, keep the compiler frozen and do all execution with synthetic accounts in LiteSVM.

* InitMarket (0). An admin signature, writable program-owned uninitialized market, initialized classic SPL mint and valid public-user-fund configuration must create the wrapper and market with the admin, mint, authenticated slot, initial price, manual oracle, physical capacity and per-asset defaults. IDs start at one. A duplicate, malformed mint, invalid fee, horizon, risk envelope, price or size must fail atomically. Use named checked inputs, a packed market header and bounded per-asset writes. See v16_program.rs 2081–2146, 2684–2707 and 5485–5600.
* InitPortfolio (1). Require the owner signature and writable program-owned market and portfolio. Reject a previously initialized destination before validating market contents. The market must be live, valid, within capacity and outside matured permissionless resolution. Grow short funded destinations to 9419 bytes. Clear previous contents, write kind 2 and v16 provenance binding both account keys and the owner, sixteen empty legs with ADL_ONE, max(clock, market.current) as last fee slot, and a checked nonzero incarnation ID. Normalize legacy next ID zero to one. Advance the wrapper sequence and materialized portfolio count exactly once. Preserve all unrelated bytes. Reject overflow, unauthorized and stale requests without committing any writes. No CPI. See v16_program.rs 816–824, 2332–2362, 5603–5665 and v16.rs 7089–7105.
* First TradeNoCpi (6). After opening and funding two distinct portfolios, use both owner signatures, writable program-owned accounts, active asset, current portfolios, valid signed nonzero magnitude, execution price, fee and sufficient margin. Check price handling, fees, invariants, opposite exposure and market and portfolio state byte for byte. A failed trade rolls back. See v16_program.rs 5790–5948 and 6202–6242. A reference trade consuming candidate-created accounts tests interoperability only.

## First slice

Target InitPortfolio on valid upstream-created live markets first, using existing checked account growth, record views for wrapper counters and legs, bounded writes to clear opaque regions, and explicit overflow rejection. Treat oversized data as unsupported until the compiler can both grow short data and clear undeclared trailing bytes. Compare full accounts, signed transaction, errors, CPI and fee, record CU separately. Include repeated opens, rollback and a separate non-trading program to exercise the same capability. Keep the nine-selector baseline unchanged.

## Frozen compiler results

The [standalone handler](../src/init_portfolio_v16.root) compiles to 66,280 bytes, SHA-256 `dd3bc5cb3115d5ed9dff5e1885a8de69b0737a71a66a76beb60e0769ae88bcb4`. Keep it separate from the nine-selector build. The checked source binds an owner signer, a writable program-owned market prefix and a writable program-owned destination that can grow. Existing v16 market checks are reused. The declared offsets cover the canonical destination. Three bounded clears reset the balances, legs and remaining data. Each empty leg receives its nonzero ADL factor using an exclusive record view. The wrapper and engine counters each have an overflow check.

The [replay](../tests/check_initialization.py) compares signed transaction bytes, fees, CPI, errors including instruction index, and all tracked accounts including mint, users, extra portfolio, vault and payer. Failed transactions must restore every tracked account except the payer fee. Successful opens must match a separate byte reconstruction. The slot is explicit because the VM default clock is nonzero. Counts apply only to the selected cases.

**64 of 68 paired opening transactions matched** across 21 commits and 43 rejections. These include dirty and short destinations, consecutive calls, rollback after growth, malformed data, legacy ID zero, ID and count overflow, permission failures, both program owners, account counts 0–4, market identity, stale boundaries and live-mode checks. The [independent ticket program](../tests/issue_ticket.root) passed three initializations and three rollbacks using registry serials, new and dirty storage, and packed seat records.

| Difference | Pinned Rust | Frozen Rootbit | Consequence |
|---|---|---|---|
| 9,420-byte dirty destination | Commits and clears the entire account | Rejects with custom 5 | A grow account cannot clear its undeclared tail in this compiler. Check a general explicit clearing operation on grow accounts in the language repository. |
| 32-byte zero market | Custom 3 | Custom 5 | The account prefix length check precedes the header magic check. A general solution needs checked staged access to shorter prefixes. |
| Canonical destination, 25,000 CU | Aborts | Commits at 23,655 CU | A transaction can succeed only on the candidate. |
| Empty destination, 50,000 CU | Commits at 26,959 CU | Aborts | Bytewise zero extension plus explicit clearing costs more than the reference. |

The first probes exposed the oversized and short-market differences. A dirty 9,419-byte destination at capacity one cost 23,655 CU versus 26,855 in Rust. Starting with zero bytes cost 61,335 versus 26,935. Both resource counterexamples remain in the regression suite. No budget padding, automatic route substitution or compiler specialization was added. The results do not establish general equivalence, complete validation of inconsistent markets or an aggregate efficiency advantage.

## First trade interoperability

Six histories ran at capacities 1, 2 and 5, each with a positive one-million-unit order at zero bps and a negative order of equal magnitude at 30 bps. Each starts with a real reference InitMarket transaction. The candidate path opens two portfolios with this standalone ELF, deposits 500,000,000 units per portfolio and tops up insurance by 100,000 with the pinned nine-selector Rootbit ELF. The reference path uses Rust throughout. A fresh VM loads the corresponding ELF for each transaction, carrying forward every tracked account including the fee payer. These are separate transactions, with no cross-ELF atomicity claim.

The **Rust TradeNoCpi handler** consumes both paths. The zero-size trade reverts, the subsequent valid trade opens opposite positions in the requested asset. Both histories match at every step. The [Rust host validator](../tests/validate_initialization.rs) additionally checked market shape and portfolio consistency on 12 actual candidate openings and 12 post-trade account pairs. The two reference calls on already equal inputs are interoperability checks. They cannot establish a Rootbit implementation of price normalization, fee and residual settlement, margin recertification, source liens or oracle updates. These remain necessary for tag 6. The full dynamic InitMarket writer and integrated dispatch of the new actions remain outside this experiment.

## Growth trial on the local v4 compiler

The experimental compiler referenced in [Joined](JOINED.md) permits
explicit zero_tail on an owned, writable grow account. Run the driver
below with --growth to use this composition, clear oversize destinations
and start the six candidate histories with the matching Rootbit market
initializer. The expanded matrix matched 101/104, including all 36
additional dirty-storage and repeat checks. The ticket registry passed
eight issues and eight atomic double-issue rollbacks. The Rust host
predicates revalidated twelve openings and twelve post-trade states.

A short market still returns custom 5 rather than the original custom 3.
At 25,000 CU the fixed-size destination succeeds only in Rootbit. At
50,000 CU the empty destination succeeds only in Rust. Growing from
empty storage cost 61,334 CU in Rootbit and 26,941 CU in Rust for a
two-slot fixture. This rules out a general performance claim. A future
bulk-clear proposal needs independent workloads and unchanged state,
bounds and failure behavior. The [joined](JOINED.md) first-fill driver
also exercises a restricted trade handler compiled into the same ELF.

## Reproduce

Prepare the pinned wrapper, host library, solders 0.29.0 and the ELF at `build/v16-sbf/percolator_prog.so` as in [Integration](INTEGRATION.md) and [Histories](HISTORIES.md). Set ROOTBIT_HOME to the absolute compiler checkout. Use Python 3.13 with assertions enabled. Append .exe to the validator output path and invocation on Windows.

~~~sh
rustc --edition 2021 tests/validate_initialization.rs --extern percolator_prog=build/host/debug/libpercolator_prog.rlib -L dependency=build/host/debug/deps -o build/validate_initialization
python -I -B tests/check_initialization.py build --validator build/validate_initialization
~~~

The driver writes `build/init-portfolio.csv` and requires all four recorded differences and all other matches. Pass `--strict` to fail on any remaining difference after the complete replay. Omitting the validator skips and reports only the host recheck. Run the nine-selector regression suite separately before changing any integrated route.
