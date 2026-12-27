# Percolator V16 instruction coverage

The guarded build handles **9 of 50 tags (18%)**. The experimental
`--positions --rust-transfers` build handles **12 of 50 (24%)**, including
those nine. The [lifecycle build](../tests/check_lifecycle.py) adds the
two settlement routes for 14 tags. The [economic program](ECONOMIC_CYCLE.md)
links **31 of 50 tags (62%)** in one image. This measures dispatch
coverage only. A tag can have a handler
and still differ from Rust on valid inputs, errors or compute limits.

Count the distinct numeric arms in the [pinned Rust decoder](https://github.com/aeyakovenko/percolator-prog/blob/da64be639168b496833dd4c701607a94fcb06b6c/src/v16_program.rs#L2683-L2942).
The source matches the [recorded SHA-256](../tests/check_v16_attribution_rust.py)
after LF normalization. Compare that set with `ROUTES` and the additions in
[`link_recipe`](../tests/check_v16_integrated.py) and the recipes for
[marks](../tests/check_crank.py), [observations](../tests/check_observations.py),
[reserves](../tests/check_claims.py), [settlement](../tests/check_settlement.py)
and [recovery](../tests/check_cycle_recovery.py), then check the final
[economic recipe](../tests/check_economic.py).
Tag 9 takes two account lists
but counts once. Opening, increasing, reducing, closing and reversing a
position all use tag 6.

| Profile | Tags and instructions |
|---|---|
| Guarded transfers and insurance | 3 Deposit, 4 Withdraw, 9 TopUpInsurance, 54 SyncInsuranceLedger |
| Guarded policy updates | 37 UpdateLiquidationFeePolicy, 38 ConfigurePermissionlessResolve, 49 UpdateMaintenanceFeePolicy, 58 UpdateFeeRedirectPolicy, 59 UpdateMarketInitFeePolicy |
| Experimental additions | 0 InitMarket, 1 InitPortfolio, 6 TradeNoCpi |
| [Portfolio retirement](PORTFOLIO_CLOSE.md) | 8 ClosePortfolio (stored owner, canonical empty state) |
| Crank and price sources | 5 PermissionlessCrank, 34 ConfigureHybridOracle, 62 ConfigureAuthMark, 63 PushAuthMark |
| Resolution, reserves and payout | 19 ResolveMarket, 24 TopUpBackingBucket, 30 CloseResolved |
| Shutdown and recovery | 40 UpdateAssetLifecycle (action 3 only), 43 ForfeitRecoveryLeg |
| [Stale resolution and forced close](RECOVERY_EXIT.md) | 39 ResolveStalePermissionless, 64 ForceCloseAbandonedAsset |
| [Live reduction and reset](PEER_EXIT.md) | 44 RebalanceReduce, 45 FinalizeResetSide |
| [Fee policies](FEE_POLICIES.md) | 51 UpdateBackingFeePolicy, 55 UpdateTradeFeePolicy |
| [Authority rotation](NEXT_TAGS.md) | 32 UpdateAuthority, 65 UpdateAssetAuthority |
| [Secondary collateral setup](EXTRA_TAG.md) | 60 UpdateBaseUnitMints (four accounts, empty market) |

The [combined keeper](OBSERVATIONS.md) uses tag 5 for an [active leg](ACTIVE.md),
two flat observations and [liquidation or recovery](DISTRESS.md).
[Positive payout](CLAIMS.md) extends tag 30. Count each tag once across profiles.
The [single ELF](../tests/check_economic.py) keeps the single external feed
and five-account reserve deposit restrictions. Five tag 5 layouts and
two tag 9 layouts bring the number of handlers to 36. Revaluing and
liquidating [two live legs](MULTI_LIVE.md) and [repeated mixed refreshes](MIXED_FOLLOWUP.md)
use an existing layout. A single [counted layout](VARIABLE_LEGS.md)
handles three to fourteen observations in 19 to 52 bytes.

## 19 tags without a handler

| Area | Count | Rust tags |
|---|---:|---|
| Matcher, CPI and batch trades | 4 | 10, 66, 67, 68 |
| Portfolio and market closure and PnL | 3 | 13, 28, 46 |
| Oracles and asset lifecycle | 3 | 35, 36, 69 |
| Backing, insurance and recovery | 7 | 41, 42, 50, 52, 53, 56, 57 |
| Authorities, fees and base currencies | 2 | 48, 61 |

The owner-signed path uses Rootbit's terminal `close_owned` for the
9,419-byte portfolio. Cleanup by a different market authority after
resolution remains outside the supported domain. Coverage counts this
partial tag once, just like the partial lifecycle route.

## What the tests establish

[Position tests](POSITIONS.md) cover two matched portfolios with fixed
manual prices, a fixed clock and zero funding. [Opening tests](MULTISLOT.md)
exercise up to 14 configured assets in up to 32 allocated slots. Closing a
position frees a leg. Closing the portfolio itself requires tag 8.

The 373 position observations, 533 opening observations and 21 extended
portfolio observations include setup and rejection cases. The separate
[5,450 historical comparisons](BEHAVIOR.md) exercise only the original
nine tags. [Budget differences](CU_BOUNDS.md), two [market and portfolio
error pairs](TRADE_ERRORS.md) and [compound initialization errors](DYNAMIC_MARKET.md)
remain visible. The separate Trade profile fixes the duplicate-portfolio code.
These samples cannot establish equivalence across all market histories.
