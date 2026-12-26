# Single ELF migration contract

This experimental milestone tests Rootbit v4 using a separate program
target. Compile the same nine selectors into one ELF. Tag 9 must select
the five or six account form from account arity. Use the exact same
checked source programs and named ABI errors as in the existing lanes.
No selector or state layout may be embedded in the compiler. A program
must reject unknown selectors. Malformed instruction data takes precedence
over missing accounts. Reference transfers, policy writes, insurance
deposits and ledger synchronization must compose in one transaction.
An error in a later instruction must restore every earlier account and
preserve the same CPI history, error code, instruction index and fee as
the reference.

Replay against the upstream v16 program in paired LiteSVM instances with
the same signed transactions. Keep all previous lanes, count the 219
five-account top-up pairs once, and report the existing budget edge
differences separately. Require successful mixed transactions and
rollback checks across market capacities 1, 2 and 5. Record coverage
limits separately from matches. These are tests of samples, never an
upgrade or a mainnet deployment.

## Original frozen attempt

The C13 development snapshot could link the individual trials. Combining
their routes first failed at decode_first, which required a unique tag
for every entry. Disabling decode_first in a diagnostic compile could
not deliver the same wire error priority. It then rejected a total of
46,643 instruction words before dispatch. Of those, 16,735 were in
entry bodies and 29,908 were behind calls to shared procedures. This
motivated testing a general distinction between directly jumped-to
bodies and procedures reached by relative calls.

## Design and failures

The general linker now checks actual signed 16-bit branch distances and
the 32-bit range of relative calls independently. With decode_first,
overloads must agree on the wire width and have distinct fixed account
counts. The longest fitting declared prefix is selected exactly once.
An invalid ledger supplied as the sixth account cannot fall back to a
five-account call. This program uses the upstream rule of ignoring
unconsumed account positions after a recognized form. The original
data-length checks are still exact.

The first linked image measured 374,248 bytes. All 4,230 existing
transfer, insurance and policy rows agreed. That result concealed
contract differences. The new transfer controls first exposed 79
differences in 434 comparisons on the two-handler trial. The first
corrected integrated image measured 437,960 bytes. All 434 passed, but
the same account contracts exposed 40 differences in 108 top-up
comparisons, including 16 different acceptance decisions.

The generic token declaration was insufficient for the required error
order. Both top-up forms now share the typed classic SPL layout and
decoding checks with the transfers. They validate the token owner,
size, option encodings, token state, mint and authorities at their
respective stages. A nested include failed the Rootbit source reader.
Each entry now includes those same fragments at top level. The earlier
manual-pricing trial is separate. The frozen workload CSV is retained,
while the obsolete compiler snapshot and binaries are external controls.

* The new ledger trial alone measured 140,576 bytes and matched 751/751
  on its historical suite. Its ELF SHA256 is
  `0adf840947bd17db6af07773c067779164464ccf20701014dc95bf1796d43ba3`.
  The LF CSV SHA256 was
  `7427d4765f351e82efb975eaee513fa09df6bcae35fd52e3f257dd13bde5d85b`.
  The original frozen control still matched 743/751.
* The next integrated build measured 441,144 bytes and matched 108/108
  top-up contract checks. An expanded transfer matrix then exposed 76
  more differences in 654 rows, including 66 asset, nine domain and one
  boundary case. Revised transfer decoding and postconditions produced
  a 451,504-byte trial that passed those 654 rows. The final source
  reduced that size to 447,704 bytes. A further 24 aggregate cases
  exposed nine strict differences. They remain in the gate.

## Final paired replay

The same final ELF was loaded for every lane. Ten account layouts across
nine selectors share one entry point in [the integration driver](../tests/check_v16_integrated.py). Each comparison executes upstream
and candidate separately in local LiteSVM instances. No live transactions
are submitted.

| Lane | Scope | Matching comparisons |
|---|---|---:|
| transfer | Deposit and Withdraw, tags 3 and 4 | 1703/1703 |
| ledger | TopUpInsurance, tag 9 with five accounts | 282/282 |
| ledger | TopUpInsurance, tag 9 with six accounts | 337/337 |
| ledger | SyncInsuranceLedger, tag 54 | 132/132 |
| policy | Policy changes and permissionless resolution settings, tags 37, 38, 49, 58 and 59 | 1776/1776 |
| mixed | All ten forms in each transaction, plus late checks | 180/180 |
| ledger_contract | Token, metadata and market controls on both top-up forms | 252/252 |
| contract | Core transfer cases and additional aggregate configurations | 669/678 |
| edges | Additional metered transfer scenarios | 102/110 |

These total 5,433 matches in 5,450 **comparisons**. Some lanes deliberately
reuse input transactions. The denominator measures test rows, not unique
histories, distinct use cases, protocol coverage or readiness. The 219
older insurance checks are a subset of the 282 top-ups and were counted
only there. Logs and identical CU use are outside the equality criterion.
See [report summaries and LF digests](INTEGRATION.csv). CU sums there cover
successful transactions with matching observations only.

All 180 mixed tests compared signed transaction bytes, exact status
and failing instruction index, all state accounts, fees, grouped CPI
instructions and invocation depth. They include 42 committed transactions
and 138 rollbacks. A 665-byte successful transaction contains all nine
selectors plus the second tag 9 form. At capacity one it consumed 125,365
CU upstream and 58,107 CU in this build. The independent assertions also
check token deltas, capital, insurance, market totals, policy fields and
actual CPI targets, accounts and amounts. Rejecting a late operation
restores all five state accounts, including the originally nonzero ledger
tail. The transaction fee is still charged.

Across the original 643 matching successful transfer observations in
the 1,703-row lane the measured sums were 21,398,979 CU upstream and
10,016,761 CU here, a 53.19% reduction for this workload. Neither the
inputs nor the scope of this program justify extrapolating that number
to other instructions or general Rust performance. The complete upstream
ELF is substantially broader than this nine-selector port.

### Strict failures

* The aggregate configurations `both_group`, `high_capital` and
  `total_low` are mutations of the funded state. Eight transactions
  succeeded only upstream. In one withdrawal both sides rolled back
  but reported different errors. Two stronger checks in this port
  reject the malformed group identity or inconsistent capital totals.
  The strict gate reports these differences regardless of whether a
  normal initialization history can produce those states.
* The reference used its full budget and the candidate completed
  both transfers in four span configurations. Only two errors explicitly
  identify exhaustion. The [other six](CU_EQUIVALENCE.md) are generic aborts. Spans 109
  and 139 were tested at 200,000 CU and 949 and 1179 at 1,400,000 CU.
  All eight stay visible. Only a subset of synthetic states has been
  independently reproduced by public initialization instructions.
* The upstream ELF still initializes the market and portfolios and
  produces the starting trade histories. The nine selectors cannot
  independently bootstrap the protocol. Arbitrary histories, all fault
  combinations, the remaining instructions and formal equivalence are
  outside this trial.

## Reproduction

Run from the root of this repository. Keep the [Rootbit compiler checkout](../README.md)
at the revision used for the report, either in the sibling directory
`../rootbit` or at the absolute path given by `ROOTBIT_HOME`.
The [loader](../tests/toolchain.py) requires a checkout containing
`rb/dispatch.py`. It checks the imported path. It does not select a Git
revision. Use Python 3.13 and keep assertions enabled.

### Build the integrated program

The [driver](../tests/check_v16_integrated.py) reads the [checked sources](../src/)
and compiles the entire selector table before running any tests. Building
alone needs neither LiteSVM nor the reference binary.

    python -I -S tests/check_v16_integrated.py build --build-only

The expected file is
`build/integrated-fe241167255b/percolator_rootbit.so`. The directory
suffix uses the first 12 hexadecimal characters of the ELF digest.
Compare the full digest below before claiming a matching build.
A different digest creates a separate directory.

### Prepare the reference and local VM

Use an isolated Python environment. Install the pinned runtime and prepare
the unmodified Rust release from [the wrapper revision](https://github.com/aeyakovenko/percolator-prog/tree/da64be639168b496833dd4c701607a94fcb06b6c).
Its Cargo manifest pins [the engine revision](https://github.com/aeyakovenko/percolator/tree/143e68c4917ed0400a27b952f036a5677047cd84).
The Rust checkout and Solana SDK are needed only when building that reference
locally. If the exact release ELF is already available, place it at
`build/v16-sbf/percolator_prog.so` and skip the Rust build.

    python -m pip install -r requirements.txt

For a new wrapper checkout, the following example uses the sibling
directory `../percolator-prog`. Fetch the locked dependencies with the
host Cargo. For the final command use Solana platform-tools v1.52 with
its `rust/bin` first on PATH and RUSTC pointing to its rustc. The command
assumes cargo-build-sbf and the platform tools are already installed.

    git clone https://github.com/aeyakovenko/percolator-prog.git ../percolator-prog
    git -C ../percolator-prog checkout --detach da64be639168b496833dd4c701607a94fcb06b6c
    cargo fetch --locked --manifest-path ../percolator-prog/Cargo.toml
    cargo build-sbf --no-rustup-override --skip-tools-install --manifest-path ../percolator-prog/Cargo.toml --sbf-out-dir build/v16-sbf -- --locked --offline

Check the two ELF digests in the table below. The runner refuses an
unexpected upstream digest. Toolchain or path differences may change a
build. Keep instrumented binaries used for [cost attribution](ATTRIBUTION.md)
out of the reference path.

The transfer runner reads the six original synthetic snapshots directly
from [v16.json](../fixtures/v16.json). Each payload is decompressed and
checked against its embedded digest. The ledger lane checks its reference
workload against [ledger-frozen.csv](../fixtures/ledger-frozen.csv).
The remaining histories are built by sending local instructions to the
original ELF. The test keys and balances are synthetic. No RPC, wallet,
external token account or manual snapshot extraction is required.

### Run and interpret the comparison

Run the mixed lane first, then the complete suite.

    python -I tests/check_v16_integrated.py build --lane mixed
    python -I tests/check_v16_integrated.py build

At the recorded revision the first command exits 0 and the second exits 1.
The full run should print `failed lanes contract, edges`. The runner
continues after a failed comparison. A traceback, input failure or missing
report is a separate problem. To isolate the two open lanes, run

    python -I tests/check_v16_integrated.py build --lane contract --lane edges

Available lanes are `transfer`, `ledger`, `policy`, `mixed`, `ledger_contract`, `contract` and `edges`.
See [the transfer contract report](CONTRACT.md) for the nine stricter
outcomes and an independent reconstruction of successful post-states.
The standalone two-instruction build has a different digest. Its CU
figures must not replace the values measured on the integrated ELF.

### Check the archived reports

The runner writes raw CSVs next to the integrated program. Compare each
with the LF-normalized checksum in [INTEGRATION.csv](INTEGRATION.csv).
This short Python check runs from the root after the full comparison.
Use the unmodified bytes when checking ELF digests.

~~~python
import csv
from hashlib import sha256
from pathlib import Path

folder = Path("build/integrated-fe241167255b")
with Path("reports/INTEGRATION.csv").open(newline="") as stream:
    rows = list(csv.DictReader(stream))
for row in rows:
    raw = (folder / row["report"]).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(raw).hexdigest() == row["sha256_lf"], row["report"]
assert sum(int(row["rows"]) for row in rows) == 5450
assert sum(int(row["matched"]) for row in rows) == 5433
~~~

| ELF | SHA256 |
|---|---|
| Upstream v16 | `8c1d180ec7a0a37edb07069615e33e26659998452c0cbc0f4f4e9b22351bc961` |
| Integrated experimental | `fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f` |
