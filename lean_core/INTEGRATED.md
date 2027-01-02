# Integrated Lean Core on Rootbit

> Historical record for the 54c7ebe ABI. Reproduce these numbers and limits
> from [84c1302](https://github.com/SrMessiSOL/percolator-rootbit/tree/84c1302d6ece68b27dcb60697a200261ab083746).
> See [current scope, commands and verification evidence](REFERENCE.md) for 521fd3c.

The [23 rows of Core](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Program.lean)
at `54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd` are the scope. This is a
source implementation in Rootbit. The original ELF is used only in tests.
The separate Rust V16 regression target remains frozen.

## Reproduce

Use the [Rootbit compiler at 7159c2d](https://github.com/SrMessiSOL/rootbit/tree/7159c2dcf87ed3c444433e44cd09cdfb584a586b)
and Python 3.13. From this repository's root, with a clean virtual environment
and the compiler in a sibling directory, run

```sh
export ROOTBIT_HOME="$(cd ../rootbit && pwd)"
test "$(git -C "$ROOTBIT_HOME" rev-parse HEAD)" = 7159c2dcf87ed3c444433e44cd09cdfb584a586b
python -m pip install --no-deps --only-binary=:all: --require-hashes -r "$ROOTBIT_HOME/tools/security/z3.lock" -r "$ROOTBIT_HOME/tools/security/litesvm.lock"
python -I lean_core/integrated.py --output core-rootbit.elf
```

The output path must be new. Omit `--output` to check without saving.
[CI](../.github/workflows/lean-integrated.yml) rebuilds in a fresh Python
process, compares bytes and uploads the ELF and the measured report.
LiteSVM runs local transactions only. Test wallets and blockhashes can
change between runs. Both sides of a comparison receive the same signed
transaction. Reproducibility of the build concerns the executable bytes.

| Program | Bytes | SHA-256 |
|---|---:|---|
| Lean Core | 265,912 | `02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf` |
| Previous Rootbit | 286,304 | `19663c7c762316f0cd155dfe61cb8ad40e38783d2ebf15b99b6c3423daad46c5` |
| Rootbit Core | 277,528 | `c597b80531388ffddd3c2c8c858378b80d69b433e74601f490655b57d8e3a0e6` |

To compare costs locally in three banks, rebuild the pinned control using
the same compiler with its previous options. Use fresh output paths.

```sh
git worktree add --detach ../core-control 7e89ef30fc145c05bf813ab591c0c40cfb3e4e16
python -I ../core-control/lean_core/integrated.py --output baseline.elf
python -I lean_core/integrated.py --baseline baseline.elf --costs costs.csv --output current.elf
python -I tests/test_matcher_slots.py --image current.elf
```

CI checks both Rootbit hashes, compares identical signed transactions
with the previous build and Lean, and publishes `costs.csv`. It fails
on a larger or equal ELF relative to that control or any CU increase
in the 927 matcher cases or 84 continuous transactions. The hash of
the previous build remains pinned even when the candidate changes.

## Implementation and promises

| Tags | Operations | Review |
|---|---|---|
| 0 | Initialize DEX and vault | [DEX creation](INIT_DEX.md) |
| 2, 5, 14, 16, 22 | Create market and portfolio, wind down, resolve, select matcher | [Account contracts](README.md) |
| 4, 10 | Oracle update, refresh | [Price and settlement](PRICE_REFRESH.md) |
| 6, 7, 8, 9, 21, 24, 25 | Collateral, insurance, reward and buffer | [Accounting](MARKET.md), [payouts](PAYOUT.md) |
| 11 | Direct trade | [Empty order](trade_empty.root), [order book](trade_book.root) |
| 12, 13, 17 | Liquidate, clear, claim | [Liquidation](LIQUIDATION.md), [positions](POSITIONS.md) |
| 15 | Take over a position | [Takeover](TAKEOVER.md) |
| 19, 26 | Retire a portfolio or resolved market | [Portfolio](close_portfolio.root), [market](close_market.root) |
| 23 | Trade through the configured matcher | [CPI and shared settlement](MATCHER.md) |

**OnlyIf** — Direct orders require both portfolio owners' signatures,
matching DEX keys, ordered distinct markets and valid positions. Matcher
orders require the taker signature, the maker's selected context, an
owner-bound call and an admissible reply. The order book checks bounds
before using market inputs. A ninth simultaneous position fails.

**Works** — Both trade routes support 0 to 16 market accounts and up to
eight positions per portfolio. For a valid fill, contracts are converted
to raw units at the current side ratio. A full close removes the entire
raw balance. Partial removals round up and additions round down. The
matcher uses the financial computation of the direct handler. Its source
is assembled before compilation by [matcher_book.py](matcher_book.py).
No modification is made to emitted machine code.

**Effect** — Settle losses before paying gains. Resolve aggregate debt
against free collateral before applying released locks or receipts.
Keep unpaid gains even when a position has no contracts. Refill locks,
check margin and staleness, and update both portfolio headers. The tests
compare errors and account bytes, including rollback of earlier instructions
when a later instruction fails. The matcher suites compare the serialized
requests, ordered accounts and the resulting external context as well.

Closing an empty portfolio requires the stored trader's signature. Any
caller may close a resolved market satisfying the recorded zero-liability
checks, but the lamports must go to its stored rent recipient. Both handlers
check overflow, return lamports and clear the retired account. The source
and test vectors derive from the two retirement experiments in the pinned
Rootbit tree under the same project license.

## Evidence and costs

The [continuous history](economic_path.py) executes all 23 selectors
successfully on the same DEX. Only the external mint, token balances,
signers and test responder are seeded. Each executable keeps its bank
from transaction 1 through 84. The test checks the application accounts,
fees, logs, return data, inner calls and token conservation after every
transaction. No protocol account is injected between transactions.

The first three markets open through a matcher and close by direct trade.
A fourth market on the same DEX exercises partial takeover, insolvency,
liquidation, clearing and a recovery claim. The three final portfolio
payouts are 813, 0 and 387 base units. They account for all 1,200 units
deposited in this phase. The vault finishes empty. Three intended failures
check rollback after a matcher call, rejection of a dust takeover and
rollback of market resolution on a wrong claim slot. The 84 transactions
include 81 commits and three rejections.

| Signed comparison suite | Cases | Accepted | Rejected |
|---|---:|---:|---:|
| Original strict corpus | 830 | 386 | 444 |
| Ownership and CPI privilege regressions | 36 | 0 | 36 |
| Former trade exclusions | 3 | 3 | 0 |
| DEX initialization and error precedence | 106 | 10 | 96 |
| Portfolio and market closure | 95 | 13 | 82 |
| Takeover | 126 | 60 | 66 |
| Matcher, including liquidation followed by trade | 167 | 118 | 49 |
| [Matcher v0 with lookup table](MATCHER_SCALE.md) | 760 | 552 | 208 |
| Sparse slot reservations | 3 | 2 | 1 |
| Look-only credit and simultaneous capacity errors | 7 | 2 | 5 |
| Paired lifecycle | 48 | 24 | 24 |
| Account-count boundaries | 41 | 39 | 2 |
| Selected settlement regressions | 55 | 39 | 16 |
| Seeded economic variants | 384 | 227 | 157 |

Suite counts overlap. The three historical trade exclusions also occur in
the settlement suite. The old corpus includes an independent Python model.
Lean alone determines success or rejection for the seeded economic variants.
The boundary probes exclude oversized transactions. Supplying 16 markets
in a VM test does not guarantee the signed legacy transaction fits a packet.

The 386 historical successes consumed 1,365,713 CU in Rootbit and 1,691,898
in Lean. The 444 matching rejections consumed 448,805 and 641,341.
The linked image shrank 8,776 bytes and is 4.37% larger than Lean Core.
The compiler removes redundant private stack traffic. Most of the CU
reduction comes from the matcher's position lookup and settlement changes.
The four builds below isolate the two effects on the same 760 v0 cases.
Use the same compiler for both source revisions. To measure the intermediate
builds, toggle `options["private_spills"]` after `routes, options = plan()`
and pass `check.bundle(routes, **options)` to `matcher_scale.compare`
from the current checkout. Keep the original hashes for the two CI controls.

| Matcher source | Private spills | ELF bytes | 552 successes CU | 208 rejections CU |
|---|---|---:|---:|---:|
| `7e89ef3` | Off | 286,304 | 32,085,763 | 11,853,224 |
| `7e89ef3` | On | 279,600 | 31,000,875 | 11,460,008 |
| Current | Off | 284,320 | 23,160,543 | 8,185,336 |
| Current | On | 277,528 | 22,373,367 | 7,912,080 |

| Signed history | Count | Prior Rootbit CU | Rootbit CU | Lean CU |
|---|---:|---:|---:|---:|
| Continuous Core, including failures | 84 | 189,879 | 181,463 | 211,538 |
| Historical matcher successes fitting the packet | 101 | 3,879,214 | 3,368,600 | 3,469,121 |
| Historical matcher rejections | 49 | 456,609 | 381,098 | 478,395 |
| Historical matcher successes, oversized VM only | 17 | 2,159,696 | 1,541,278 | 1,900,970 |
| Matcher v0 successes | 552 | 32,085,763 | 22,373,367 | 28,840,405 |
| Matcher v0 rejections | 208 | 11,853,224 | 7,912,080 | 10,730,720 |

Of the 910 matcher cases within the packet bound, 906 use less CU
than the previous ELF and four tie. All 17 oversized cases improve in
LiteSVM. The historical settlement-with-matcher subset still costs
1,992,545 CU versus 1,942,733 in Lean on 47 successes. The 13 closure
successes cost 6,396 versus 6,353. The v0 measurements assume an
existing lookup table. None of these costs include table setup or a
real liquidity provider.

## Trust boundary

The linked check rebuilds the ELF and inspects 98 dynamic write sites,
one fixed region, 188 scalar account read sites, ten bounded market
passes, one account lookup and two fixed closures. It also checks the
byte ranges of 187 direct field assignments. Of those, 64 are group
member assignments in refresh (4), direct trade (18), liquidation (21),
takeover (3) and matcher trade (18). A field check concerns the member
and its bytes when reached. It cannot establish the economic correctness
of the value written. Repeated outlining was rejected when it split a
record loop. It remains disabled.

The tests assume coherent program-owned records, contracts at most equal
to raw basis, protocol-bounded prices and funding values, and conventional
SPL Token accounts. Some out-of-domain states hit a local error 201.
The matcher fixtures are separate programs, not production liquidity
providers. Invalid combinations, arbitrary CPI targets, budget exhaustion,
deployment and the other programs in the upstream project remain unproved.
No Lean theorem transfers to this build. This is research software.
