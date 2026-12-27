# Integrated Lean Core on Rootbit

The [23 rows of Core](https://github.com/aeyakovenko/percolator-lean/blob/54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd/Percolator/Core/Program.lean)
at `54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd` are the scope. This is a
source implementation in Rootbit. The original ELF is used only in tests.
The separate Rust V16 regression target remains frozen.

## Reproduce

Use the [Rootbit compiler at b436a06](https://github.com/SrMessiSOL/rootbit/tree/b436a0676f289741524502934360c6c9a231c593)
and Python 3.13. From this repository's root, with a clean virtual environment
and the compiler in a sibling directory, run

```sh
export ROOTBIT_HOME="$(cd ../rootbit && pwd)"
test "$(git -C "$ROOTBIT_HOME" rev-parse HEAD)" = b436a0676f289741524502934360c6c9a231c593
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
| Rootbit Core | 286,304 | `19663c7c762316f0cd155dfe61cb8ad40e38783d2ebf15b99b6c3423daad46c5` |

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
| Paired lifecycle | 48 | 24 | 24 |
| Account-count boundaries | 41 | 39 | 2 |
| Selected settlement regressions | 55 | 39 | 16 |
| Seeded economic variants | 384 | 227 | 157 |

Suite counts overlap. The three historical trade exclusions also occur in
the settlement suite. The old corpus includes an independent Python model.
Lean alone determines success or rejection for the seeded economic variants.
The boundary probes exclude oversized transactions. Supplying 16 markets
in a VM test does not guarantee the signed legacy transaction fits a packet.

The 386 historical successes consumed 1,397,474 CU in Rootbit and 1,691,898
in Lean. The 444 matching rejections consumed 456,509 and 641,341. Across
the 118 successful matcher histories the totals were 6,038,910 and 5,370,091.
Takeover also cost more in aggregate on successes, 683,064 versus 677,729.
The larger shared trading model displaced a narrower, cheaper paired-only
implementation. Neither one aggregate nor selector coverage predicts live
execution cost. The Rootbit image is 7.67% larger than this Lean reference.

## Trust boundary

The linked check rebuilds the ELF and inspects 98 dynamic write sites,
194 scalar account read sites, ten bounded market passes, one account
lookup and the two fixed closures. It does not verify every instruction
or establish the correctness of all fixed-field writes. Enabling the
additional whole-image direct-field inspection currently reports an
unclaimed store. Repeated outlining was rejected when it split a record
loop. Both findings remain outside the supported verification profile.

The tests assume coherent program-owned records, contracts at most equal
to raw basis, protocol-bounded prices and funding values, and conventional
SPL Token accounts. Some out-of-domain states hit a local error 201.
The matcher fixtures are separate programs, not production liquidity
providers. Invalid combinations, arbitrary CPI targets, budget exhaustion,
deployment and the other programs in the upstream project remain unproved.
No Lean theorem transfers to this build. This is research software.
