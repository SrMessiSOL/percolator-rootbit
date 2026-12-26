# Percolator V16 instruction coverage

The guarded build handles **9 of 50 tags (18%)**. The experimental
`--positions --rust-transfers` build handles **12 of 50 (24%)**, including
those nine. This measures dispatch coverage only. A tag can have a handler
and still differ from Rust on valid inputs, errors or compute limits.

Count the distinct numeric arms in the [pinned Rust decoder](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs#L2683-L2942).
The source matches the [recorded SHA-256](../tests/check_v16_attribution_rust.py)
after LF normalization. Compare that set with `ROUTES` and the additions in
[`build`](../tests/check_v16_integrated.py). Tag 9 takes two account lists
but counts once. Opening, increasing, reducing, closing and reversing a
position all use tag 6.

| Profile | Tags and instructions |
|---|---|
| Guarded transfers and insurance | 3 Deposit, 4 Withdraw, 9 TopUpInsurance, 54 SyncInsuranceLedger |
| Guarded policy updates | 37 UpdateLiquidationFeePolicy, 38 ConfigurePermissionlessResolve, 49 UpdateMaintenanceFeePolicy, 58 UpdateFeeRedirectPolicy, 59 UpdateMarketInitFeePolicy |
| Experimental additions | 0 InitMarket, 1 InitPortfolio, 6 TradeNoCpi |

## 38 tags without a handler

| Area | Count | Rust tags |
|---|---:|---|
| Crank, matcher, CPI and batch trades | 5 | 5, 10, 66, 67, 68 |
| Portfolio and market closure, resolution and PnL | 7 | 8, 13, 19, 28, 30, 39, 46 |
| Oracles and asset lifecycle | 8 | 34, 35, 36, 40, 62, 63, 64, 69 |
| Backing, insurance and recovery | 11 | 24, 41, 42, 43, 44, 45, 50, 52, 53, 56, 57 |
| Authorities, fees and base currencies | 7 | 32, 48, 51, 55, 60, 61, 65 |

## What the tests establish

[Position tests](POSITIONS.md) cover two matched portfolios with fixed
manual prices, a fixed clock and zero funding. [Opening tests](MULTISLOT.md)
exercise up to 14 configured assets in up to 32 allocated slots. Closing a
position frees a leg. Closing the portfolio itself requires tag 8.

The 373 position observations, 533 opening observations and 21 extended
portfolio observations include setup and rejection cases. The separate
[5,450 historical comparisons](BEHAVIOR.md) exercise only the original
nine tags. Budget differences, duplicate portfolio error codes and
[compound initialization errors](DYNAMIC_MARKET.md) remain visible.
These samples cannot establish equivalence across all market histories.
