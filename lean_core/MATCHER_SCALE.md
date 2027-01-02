# Matcher scaling in the linked Core image

## Promise under test

* **OnlyIf** — The taker signs. Both portfolios start empty and funded. The maker has delegated to the quote program through its context. A ninth nonzero order must fail with InvalidArgument before CPI. A last quote one tick outside the taker's limit must fail with InvalidArgument at instruction two after both calls.
* **Works** — Across one to sixteen supplied markets, zero to eight orders with a fresh mark and enough collateral must succeed in this fixture. Even an empty request invokes the matcher. Supplying an extra market with a zero quantity must leave that market unchanged.
* **Effect** — The matcher receives each nonzero order once in market order, with the correct nonce, direction, previous maker side and exposure. At the mark, with zero fees, both portfolios acquire opposite positions. Each locks the rounded maintenance margin and records the initial margin. A full close restores both portfolios and markets. Failure rolls the transaction back, including matcher context writes, except for the payer fee.

These are observations against a pinned reference and a separate arithmetic model of this fixture. They do not establish arbitrary matcher behavior, deployment feasibility or universal equivalence.

## Replay

Follow [the integrated setup](INTEGRATED.md) and run `python -I lean_core/matcher_scale.py` from the repository root. The standalone run checks the linked ELF and prints a row per transaction. The last two columns are Rootbit and Lean CU. A first direction of 1 means buy and -1 means sell. `matcher_scale.compare(image, reference)` takes the same linked Rootbit and Lean bytes in that order. It returns the same rows, wire limits and separate success and failure totals.

Run `python -I lean_core/matcher_scale.py --version 1` to replay the same cases
plus 64 three-step cases at 13–16 markets. The Python entry point accepts
`compare(image, reference, version=1)`. Use `--image` for a different Rootbit
ELF and `--reference` for a different Lean ELF.

Every transaction starts with fresh application accounts in each LiteSVM bank. Both banks receive the same signed transaction. For each market count, the test varies active orders independently. Their sizes are 100, 131, 162 and so on, increasing by 31 per active row. Directions alternate by active rank. Spreading orders across the supplied markets creates gaps, including leading and trailing zeros. The two opposite starting directions exercise both maker sides. Three steps open, increase, then reduce to the original exposure.

The model computes both portfolio headers, position bytes, market totals, context bytes and the six words of every request row from these inputs. It assumes a mark of 1,000,000, unit side ratios, fresh observations, 80 and 380 bps margins, 10,000 collateral per side and the [full-fill test responder](matcher_bulk_responder.root). The checks also compare error index and code, call depth, target, account order, fees, return data and application logs. The eight ninth-order rejections occur before CPI. The other 200 rejections roll back an earlier successful open.

## Serialized transaction boundaries

The payer and taker are different signers. The v0 fixture supplies one initialized lookup table for the sixteen writable market addresses. Program, context, maker and instructions sysvar stay in the static key list. Table setup costs are excluded. The default run measures legacy and v0 sizes for 1 through 16 markets and executes only v0 transactions of at most 1,232 bytes.

The v1 run also measures v1 sizes and executes only v1 transactions.
It puts all addresses inline without a lookup table and checks the 4,096-byte
limit. Two inline limits add eight bytes. The fixture allows 200,000 CU per
step and 1 MiB of loaded account data. A single 200,000 CU budget for all
three steps is too small for the generated 24-operation image at 16 markets.

| Format | Steps | Largest fitting market count in 1–16 | Bytes | Bytes at next count |
|---|---:|---:|---:|---:|
| Legacy | 1 | 15 | 1,231 | 1,282 |
| Legacy | 2 | 10 | 1,178 | 1,248 |
| Legacy | 3 | 8 | 1,202 | 1,291 |
| v0 | 1 | 16 | 822 | Outside domain |
| v0 | 2 | 16 | 1,138 | Outside domain |
| v0 | 3 | 12 | 1,222 | 1,280 |
| v1 | 1 | 16 | 1,294 | Outside domain |
| v1 | 2 | 16 | 1,610 | Outside domain |
| v1 | 3 | 16 | 1,926 | Outside domain |

## V1 replay

Against the checked-in `core-521fd3c.elf`, the v1 run checks 824 transactions
in LiteSVM with 616 successes, 208 expected rejections and 1,616 CPIs.
The largest three-step case uses 16 markets, eight active orders and
25 accounts in one 1,926-byte transaction.

## Results with the same signed transactions

The [linked build](INTEGRATED.md) uses Rootbit `7159c2d`. CI compares
the same 760 v0 transactions in three banks. The revised image consumes
less CU than both controls on every row of this particular matrix. The
historical cases in the integrated report have a different distribution.

| History | Transactions | Prior Rootbit CU | Rootbit CU | Lean CU |
|---|---:|---:|---:|---:|
| Empty | 16 | 265,837 | 104,685 | 227,463 |
| Open | 200 | 6,115,194 | 3,877,192 | 5,968,914 |
| Open and close | 200 | 13,196,668 | 9,063,256 | 11,726,500 |
| Increase and reduce | 136 | 12,508,064 | 9,328,234 | 10,917,528 |
| **All successes** | **552** | **32,085,763** | **22,373,367** | **28,840,405** |
| Limit rollback | 200 | 11,776,860 | 7,875,456 | 10,619,712 |
| Ninth order | 8 | 76,364 | 36,624 | 111,008 |
| **All rejections** | **208** | **11,853,224** | **7,912,080** | **10,730,720** |

With zero orders, going from one to sixteen markets costs an extra
4,848 CU in the new image, against 22,218 previously. One buy costs
7,098 CU at one market and 11,946 CU at sixteen. Eight orders across
sixteen supplied markets cost 33,178 CU versus 51,118 previously and
50,773 in Lean with a buy first. The work still grows with the number
of accounts. The [slot cache](MATCHER.md) avoids a second search and
repeated settlement of unchanged positions.

## Baseline

Measured with port `7e89ef30fc145c05bf813ab591c0c40cfb3e4e16` and compiler `b436a0676f289741524502934360c6c9a231c593`. The linked Rootbit image was 286,304 bytes with SHA-256 `19663c7c762316f0cd155dfe61cb8ad40e38783d2ebf15b99b6c3423daad46c5`. Lean Core at `54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd` was 265,912 bytes with SHA-256 `02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf`.

All 760 transactions matched, including 1,424 inner calls. Holding active orders at zero and increasing supplied markets from one to sixteen raised Rootbit cost from 5,506 to 27,724 CU and Lean cost from 5,583 to 22,845 CU. With one buy at the same two capacities Rootbit rose from 8,192 to 30,606 CU and Lean from 8,818 to 26,080 CU. These contrasts isolate the additional cost of supplied accounts for this workload. They do not identify which compiler transformation can safely remove it.
