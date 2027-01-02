# What does a market cost in TradeWithMatcher?

We varied the number of supplied markets independently of the number of active orders in [Percolator Lean Core at 0135f5c](https://github.com/aeyakovenko/percolator-lean/tree/0135f5c79c61e004714d6f171051e82513ccda84). We then tested a [small change to the first pass](flat-markets.patch) against the same signed transactions. Both versions of Core in the comparison are Lean builds. The fixture and test matcher come from percolator-rootbit.

[Measurements](measurements.csv) · [Replay](replay.py) · [Local Lean proof](FlatLook.lean) · [GitHub Actions](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/53327429123)

## One order, 16 different account lists

With two funded portfolios starting empty, **one buy added 3,679 CU at every market count from 1 through 16**. Going from one supplied market to sixteen added 16,602 CU whether we placed zero orders or one buy.

| Stock Core in LiteSVM | 1 market | 16 markets | Extra CU |
|---|---:|---:|---:|
| Zero active orders | 5,278 | 21,880 | +16,602 |
| One buy on market 1 | 8,957 | 25,559 | +16,602 |
| Cost of activating the buy | +3,679 | +3,679 | |

Both calls invoke the matcher once. Even an empty request advances the request number. The totals include the CPI and the test matcher. Each extra market adds an account and an 18-byte order row. These are whole-transaction measurements. They do not isolate the cost of loading an account.

The original test places the buy in the middle of the list. The `same-buy` control keeps it on market 1 for every list length. Both produced the same CU at all 16 lengths. The [historical control](../../lean_core/MATCHER_SCALE.md) reproduced 5,583 / 22,845 CU and 8,818 / 26,080 CU on `54c7ebe`. The current comparison uses the updated [520-byte market and 968-byte portfolio](https://github.com/aeyakovenko/percolator-lean/blob/0135f5c79c61e004714d6f171051e82513ccda84/Percolator/Records.lean).

## What changes with actual positions?

The [client](https://github.com/aeyakovenko/percolator-cli/blob/10291d6dca13aae6384155c25500b9e23dc07aa4/src/next/core.ts#L130-L139) takes the union of order markets and both portfolios' position markets. The first table deliberately supplies extra markets to measure scaling. For a test using that rule we gave each portfolio seven positions in separate markets and opened one new trade in a fifteenth. All 15 market accounts are needed.

| Transaction | Stock CU | Patched CU | Change |
|---|---:|---:|---:|
| One buy, 15 required markets, seven prior positions per side | 28,686 | 27,123 | −1,563 (−5.45%) |
| No orders, 16 required markets, eight prior positions per side | 26,280 | 24,592 | −1,688 (−6.42%) |
| One increase, eight shared position markets | 21,071 | 20,990 | −81 |
| Eight increases, eight shared position markets | 49,500 | 49,580 | +80 (+0.16%) |
| One buy, 16 supplied markets, empty portfolios | 25,559 | 22,503 | −3,056 (−11.96%) |
| No orders, 16 supplied markets, empty portfolios | 21,880 | 18,712 | −3,168 |

The empty-portfolio increment for 15 extra markets fell from 16,602 to 13,632 CU (−17.89%) with either zero orders or one buy. This percentage applies only to the increment.

Across [860 paired executions](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/53327429123/job/165149992024) the patched binary used less compute in 851 and more in nine. All 652 successes and 208 expected rejections matched the model. The nine increases were 10–80 CU when both portfolios already held positions in every market and each market traded. Two controls overlap at one market. The binary grew by 120 bytes. These workloads are deliberately varied and carry no traffic weights.

We set aside an [earlier version](https://github.com/SrMessiSOL/percolator-rootbit/blob/6815b5a66d93a4e28d17e51625c594d239ccc127/benchmarks/matcher/flat-markets.patch) that optimized only markets where both sides were flat. It [saved 3,621 CU](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/53325645794/job/165144316428) on the padded 16-market buy but added 472 CU on the 15-market buy with existing positions.

## Proposed change

In [Op 23 lookCalc](https://github.com/aeyakovenko/percolator-lean/blob/0135f5c79c61e004714d6f171051e82513ccda84/Percolator/Core/Impl/TradeWithMatcher.lean#L109-L121), the first pass checks both sides of an untraded market. The patch makes two changes together.

1. Skip the margin recomputation for a side only when its long and short sizes, both cached margins and lock are all zero. A flat position may still carry unpaid gains. The credit logic still runs.
2. For a zero-quantity row, reuse the first credit calculation when the two unpaid amounts are equal. Both checked additions remain in place.

Market validation, portfolio coverage, price flags, the matcher call and settlement are unchanged. We measure the combined effect. The [Lean theorem](FlatLook.lean#L83-L98) checks equality of the pure `lookCalc.eval` result, including errors, for arbitrary inputs. The workflow checks the original definition against the pinned source. This is a local equivalence result. Full upstream proof replay and review are still needed before adoption.

## Reproduce

The [workflow](../../.github/workflows/matcher-market-counts.yml) builds the pinned Core and the same Core with the patch applied using Lean 4.36.0 and lean-svm `7f54579` with `--certify`. The stock ELF matches the [upstream manifest](https://github.com/aeyakovenko/percolator-lean/blob/0135f5c79c61e004714d6f171051e82513ccda84/programs.json). With both ELFs and the Python dependencies from the workflow, run the following from the repository root.

```sh
export ROOTBIT_HOME=/path/to/rootbit-at-7159c2d
python -I benchmarks/matcher/replay.py stock/percolator.so candidate/percolator.so
cmp measurements.csv benchmarks/matcher/measurements.csv
```

Each ELF receives 860 signed v0 executions in isolated LiteSVM banks using solders 0.29.0, a lookup table and a [full-fill test matcher](../../lean_core/matcher_bulk_responder.root). The 760 original executions include 552 successes and 208 expected rejections. The 100 additional controls include fixed buys, shared and disjoint positions, and equal or unequal gains with varying pool balances. Some controls intentionally coincide at one market.

The harness checks final account bytes against the fixture model, expected errors and rollback, the CPI payloads and account order, fees, return data and application logs. All cases use a fresh mark and zero trading fees. Mainnet costs, other matchers and the frequency of each workload are outside this measurement.

## Build evidence

[Stock build](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/53321391493/job/165130753251) · [Patched build](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/53322260614/job/165133509401) · [Lean theorem](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/53327429123/job/165149912874) · [Stock-only control](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/53325163509/job/165142796931)

| Artifact | SHA-256 |
|---|---|
| Stock Core, 279,376 bytes | `17a3bbf84248d6e411e3cca3a27508e8336ef7d54e0439effd6cd6dac4482d07` |
| Patched Core, 279,496 bytes | `bdc6844d1324a28743b174dea7ee8291c1c3cb30dba944f6f207e7e740d3904d` |
| Full-fill test matcher | `5881e295fd21e7b7eb8b9e1c89b00b286505e730f75787c2badb7c28291bb79b` |
| Paired CSV | `f6cc60f9bc25926fb38f7c20765c76c69f8b49b106075d6edbe315bb23ddc93b` |

The compiler reported no data-length read-bounds certificate for either build. The equivalence claim above is confined to the scalar evaluator.
