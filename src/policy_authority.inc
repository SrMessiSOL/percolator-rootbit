require market.mode <= 2 else 33
require is_zero(market, 16, 32) == 0 else 25
require market.admin == admin.key else 25
