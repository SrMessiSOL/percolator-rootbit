# Both adverse lag and the base notional round up independently.
view validated = tail(market)[selected] as CrankAsset
    let item_target:u64 = validated.target
endview
var adverse:u64 = 0
if side == 0
    if next_price > item_target
        adverse = next_price - item_target
    end
else
    if item_target > next_price
        adverse = item_target - next_price
    end
end
let penalty:u128 = ceil_charge(quantity, u128(adverse), 1000000)
let notional:u128 = ceil_charge(quantity, u128(next_price), 1000000)
portfolio.maintenance = margin(notional, mm_bps, mm_min) + penalty
portfolio.initial = margin(notional, im_bps, im_min) + penalty
portfolio.worst = notional + penalty
let support:u128 = claim * next_rate / scale
require support <= backed else 34
let usable:u128 = portfolio.capital + support
# A fresh loss can invalidate maintenance. Store the deficit for the
# following zero-observation Crank. A previously distressed target
# never reaches this transition.
if usable < portfolio.maintenance
    require debit > 0 else 17
    portfolio.deficit = portfolio.maintenance - usable
end
portfolio.equity = i128(usable)
store64(portfolio.epochs, 16, risk)
