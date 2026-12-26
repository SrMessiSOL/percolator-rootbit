# Only one source domain can hold claims and backing. No reservations or liens.
view config = market.config[0] as Engine
    let instruments:u64 = u64(config.slots)
    var horizon:u64 = segment_limit
    if config.max_h > horizon
        horizon = config.max_h
    end
    if config.close_lifetime > horizon
        horizon = config.close_lifetime
    end
    let mm_bps:u64 = config.mm_bps
    let im_bps:u64 = config.im_bps
    let mm_min:u128 = config.mm_floor
    let im_min:u128 = config.im_floor
endview
# Deposited insurance can remain on instrument zero while another slot
# holds the fees from this pair. No active instrument may hide spending.
var budgets:u128 = 0
for index in 0..instruments limit 14
    view allocated = tail(market)[index] as ActiveCredit
        require is_zero(allocated.spent) == 1 else 34
        budgets = budgets + allocated.long_budget + allocated.short_budget
    endview
    if index != selected
        view inactive = tail(market)[index] as TradeSlot
            require is_zero(inactive.oi_long..weight_short) == 1 else 34
        endview
    end
done
require budgets == market.budget else 34
let face:u128 = market.positive + gain
let backed:u128 = old_backing + debit
let face_num:u128 = face * scale
let backed_num:u128 = backed * scale
