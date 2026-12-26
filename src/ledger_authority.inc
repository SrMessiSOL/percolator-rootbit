require is_zero(market, 1214, 32) == 0 else 25
require market.insurer == owner.key else 25
require user.mint == market.mint else 27
require user.authority == owner.key else 18
require custody.mint == market.mint else 27
validate_pda custody.authority
