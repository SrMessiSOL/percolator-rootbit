require market.group == market.key else 26
require portfolio.group == market.key else 26
require portfolio.wallet == owner.key else 26
require portfolio.credits != -170141183460469231731687303715884105728 else 37
require portfolio.pnl != -170141183460469231731687303715884105728 else 37
require portfolio.credits <= 0 else 36
require portfolio.spent <= portfolio.settled else 36
if portfolio.pnl < 0
    require portfolio.reserved == 0 else 36
else
    require portfolio.reserved <= u128(portfolio.pnl) else 36
end
require portfolio.capital <= market.total
