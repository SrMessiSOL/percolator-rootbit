require book.oracle == 3 else 34
require book.id == leg.market_id else 36
require book.life == 2 else 36
require book.raw == mark else 46
require book.effective == mark else 46
require book.funding_price == mark else 46
require book.asset_slot == market.current else 46
require book.k_long + book.k_short == 0 else 36
require is_zero(book.f..final_b_short) == 1 else 36
require is_zero(book.obligations) == 1 else 36
require is_zero(book.residual..epoch_short) == 1 else 36
require is_zero(book.spent_long..pending_short) == 1 else 17
require book.count_long == 1 else 36
require book.count_short == 1 else 36
require book.oi_long == leg.weight else 36
require book.oi_short == leg.weight else 36
require book.budget_long + book.budget_short == market.budget else 34
var original:u128 = book.weight_long
var previous:u128 = book.a_long
var mode:u8 = book.mode_long
if leg.side == 0
    require leg.quantity == i128(leg.weight) else 36
    require leg.k == book.k_long else 46
    require book.a_long == u128(leg.adl) else 36
    require book.mode_long == 0 else 17
    require book.weight_long == leg.weight else 36
    original = book.weight_short
    previous = book.a_short
    mode = book.mode_short
else
    require leg.quantity == 0 - i128(leg.weight) else 36
    require leg.k == book.k_short else 46
    require book.a_short == u128(leg.adl) else 36
    require book.mode_short == 0 else 17
    require book.weight_short == leg.weight else 36
end
require original <= 1000000000 else 34
require original > leg.weight else 34
require previous == leg.weight * 1000000000000000 / original else 34
if previous < 100000000000000
    require mode == 1 else 34
else
    require mode == 0 else 34
end
require portfolio.crystallized == ceil_charge(original, u128(0 - leg.k), 1000000000000000000000) else 34
