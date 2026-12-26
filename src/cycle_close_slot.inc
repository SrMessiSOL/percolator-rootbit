require item.id == leg.market_id else 35
require item.life == 2 else 35
require item.raw == item.effective else 35
require item.effective == item.funding_price else 35
require item.a_long == u128(leg.adl) else 35
require item.a_short == u128(leg.adl) else 35
require is_zero(item.rules) == 1 else 35
require is_zero(item.accumulators) == 1 else 35
require is_zero(item.obligations) == 1 else 35
require is_zero(item.residual) == 1 else 35
if leg.side == 0
    require leg.quantity == i128(leg.weight) else 35
    require item.count_long == 1 else 35
    require item.oi_long == leg.weight else 35
    require item.weight_long == leg.weight else 35
    item.oi_long = 0
    item.count_long = 0
    item.weight_long = 0
else
    require leg.side == 1 else 35
    require leg.quantity == 0 - i128(leg.weight) else 35
    require item.count_short == 1 else 35
    require item.oi_short == leg.weight else 35
    require item.weight_short == leg.weight else 35
    item.oi_short = 0
    item.count_short = 0
    item.weight_short = 0
end
