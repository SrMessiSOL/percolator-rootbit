# A first fill in one Rootbit program

## Contract

Keep the nine existing handlers, add a fixed one-slot market initializer,
a portfolio initializer and the opening manual-market trade. Link all
twelve selectors with ordinary dispatch, one selector having two account
lists. Require the candidate to run every operation with its own ELF and
without loading any Rust state midway through the transaction. On both
sides sign the same wire bytes and compare status, accounts, fees and
inner instructions. Reject an unsupported layout explicitly. Preserve
the earlier corpus, including divergences. This is a diagnostic program.

## Revisions and limitations

Use the signed local Rootbit v4 commit
`cf1d43af8566ecd9d6000b6c44aae0515d940ce0`. The initial link used the
original guarded transfers and fixed-size portfolio destination. It
measured 677,032 bytes. The final experiment uses the Rust transfer
rules and explicit suffix clearing after growth. It is 677,704 bytes
with SHA256 `e87ac75f481d7aa2f2da2404d94f50dbb4c598c6155ab6669bb0ef6402989b1f`.
Neither binary replaces the baseline or implements arbitrary trading.

The [application test](../tests/check_joined.py) constructs initial
accounts locally and packs seven application instructions and one
compute-budget instruction into a 1,014-byte transaction. Initialize
a market, open and fund two portfolios, top up insurance, then trade.
The same candidate handles both setup and trading. No code is switched
between instructions. The reference is the separately executed pinned
Rust ELF. The program receives empty, previously funded storage.

| One-slot transaction | Rust CU | Rootbit CU | Observation |
|---|---:|---:|---|
| Open +1,000,001 | 255,420 | 111,312 | identical commit |
| Open −999,999 | 255,422 | 111,539 | identical commit |
| Zero size | 161,456 | 109,299 | custom 9, full rollback |
| Insufficient margin | 218,419 | 111,256 | custom 14, full rollback |

All four reached three prior token calls. These costs describe a
restricted opening path with a fixed 1,400,000 CU limit. They cannot
be used to rank languages or extrapolate to the full Rust engine.

The same ELF passed 39 alternative first fills (18 commits, 21
rejections) and 15 permission checks. Rust host predicates accepted
six opening states and 36 post-trade portfolios. These tests reuse
the [isolated opening corpus](FIRST_FILL.md). They do not add 39
independent histories. Three additional valid second fills succeeded
only in Rust. An extra two-slot market failed on the candidate with
custom 5. A duplicate portfolio in the last instruction rolled back on
both sides with custom 9 in Rust and custom 2 here. The current dispatch
mapping for aliases applies to the entire image. Changing that global
value would affect unrelated handlers.

The [13 integrated reports](JOINED.csv) still describe the earlier
nine selectors. There were 5,442 matching observations in 5,450 tests
including 678/678 transfer controls and 102/110 budget controls. All
288 mixed prefixes matched and 150 committed states also passed the
host validator. The new opening comparisons are separate. Do not
claim 12 fully ported operations or equality on arbitrary states.

## Reproduction

Use Python 3.13 and solders 0.29.0. Set ROOTBIT_HOME to the local
compiler revision above. Prepare the reference as in [Integration](INTEGRATION.md)
and build the two Rust validators as in [Initialization](INIT.md) and
[write checks](WRITE_INVARIANTS.md). Use the .exe suffix on Windows.

~~~sh
python -I tests/check_joined.py build --validator build/validate_initialization
python -I tests/check_write_invariants.py build --candidate build/joined.so --validator build/validate_post
python -I tests/check_v16_integrated.py build --joined --rust-transfers
python -I -S tests/check_reports.py build/integrated-e87ac75f481d --joined
python -I tests/check_frozen.py --joined
~~~

The third command exits 1 on the budget cases. The fourth checks that
those exact reports were reproduced. The last command runs with frozen
inputs and does not load Rust binaries. Passing a regression check cannot
change the result of the strict comparison.
