require is_zero(market, 981, 16) == 1 else 17
require is_zero(market, 1056, 2) == 1 else 17
require market.positive == 0 else 17
require market.vault == market.insurance + market.total else 34
require market.budget == market.insurance else 34
require market.vault <= 10000000000000000 else 34
