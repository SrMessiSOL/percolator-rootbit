# Only an empty target can refresh without realizing PnL or selecting liquidation.
require portfolio.bitmap == 0 else 17
require portfolio.capital <= market.total else 34
require portfolio.valid <= 1 else 34
require is_zero(portfolio, 164, 176) == 1 else 34
require is_zero(portfolio, 8948, 64) == 1 else 34
require is_zero(portfolio, 9028, 24) == 1 else 34
require is_zero(portfolio, 9053, 256) == 1 else 34
require is_zero(portfolio, 9309, 102) == 1 else 34
for leg in 0..16
    let leg_start:u64 = 356 + leg * 144
    require is_zero(portfolio, leg_start, 30) == 1 else 34
    require load64(portfolio, leg_start + 30) == 1000000000000000 else 34
    require is_zero(portfolio, leg_start + 38, 106) == 1 else 34
done
for block in 0..24
    require is_zero(portfolio, 2660 + block * 256, 256) == 1 else 34
done
require is_zero(portfolio, 8804, 128) == 1 else 34
