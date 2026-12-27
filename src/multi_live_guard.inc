# Fresh matched portfolios. Fees have already moved into insurance.
var active_index:u64 = 0
if portfolio.bitmap != 3
    require portfolio.bitmap == 2 else 17
    active_index = 1
end
require portfolio.certified_bitmap == portfolio.bitmap else 34
require portfolio.valid == 1 else 34
require portfolio.equity == i128(portfolio.capital) else 34
require portfolio.capital <= market.total else 34
require is_zero(portfolio, 180, 16) == 1 else 34
require is_zero(portfolio, 212, 32) == 1 else 34
require is_zero(portfolio, 308, 32) == 1 else 34
require is_zero(portfolio, 9053, 256) == 1 else 34
require is_zero(portfolio, 9309, 102) == 1 else 34
require load64(portfolio, 9036) == 0 else 34
for spare in 0..14
    let offset:u64 = 644 + spare * 144
    require is_zero(portfolio, offset, 30) == 1 else 34
    require load64(portfolio, offset + 30) == 1000000000000000 else 34
    require is_zero(portfolio, offset + 38, 106) == 1 else 34
done
for block_index in 0..31
    require is_zero(portfolio, 2856 + block_index * 196, 196) == 1 else 34
done
require is_zero(market, 957, 16) == 1 else 34
require load64(market, 941) == 4 - active_index else 34
require load64(market, 949) >= 2 else 34
require market.last_slot == market.current else 34
require market.good_slot <= now else 34
require load16(market, 440) == 0 else 34
require load16(market, 446) == 0 else 34
require segment_limit == 1 else 17
if rate_limit == 0
    require move_limit == 10000 else 17
end
view config = market.config[0] as Engine
    let slots:u64 = u64(config.slots)
    require config.im_bps == 10000 else 17
    require config.mm_bps == 10000 else 17
    require config.im_floor > config.mm_floor else 34
    require config.mm_floor > 0 else 34
    require config.im_floor <= 1000000000 else 17
    let minimum:u64 = u64(config.im_floor)
    require config.liquidation_bps == 0 else 17
    require config.liquidation_min == 0 else 17
    require config.max_h >= config.close_lifetime else 17
    require config.max_h >= segment_limit else 17
    let expiry:u64 = now + config.max_h
endview
require u64(other) < slots else 24
var idle_budget:u128 = 0
for idle in 0..slots limit 14
    if idle != selected
        if idle != u64(other)
            view inactive = tail(market)[idle] as TradeSlot
                require is_zero(inactive.oi_long..residual) == 1 else 34
                require is_zero(inactive.spent) == 1 else 34
                idle_budget = idle_budget + inactive.budget_long + inactive.budget_short
            endview
        end
    end
done
# Stage 0 marks a fresh portfolio and stage 1 credits its peer after two
# debits. Stage 2 rechecks the observed debtor and services a deficit
# on the first surviving physical leg when necessary. A previous
# full reset of the first leg leaves the second leg at physical index 1.
var stage:u8 = 0
let risk:u64 = load64(market, 981)
if market.backing == 0
    require risk == 0 else 34
    require revision == 0 else 34
    require now - market.current == 1 else 17
else
    require revision == 4 else 17
    require now == market.current else 17
    stage = 1
    if load64(portfolio, 9012) == revision
        stage = 2
    else
        require rate_limit == 0 else 17
        require risk == 2 else 17
    end
end
if stage == 2
    require load64(portfolio, 9012) == revision else 34
    require load64(portfolio, 9028) == risk else 34
else
    require active_index == 0 else 17
    require market.positive == 0 else 17
    require load64(market, 1029) == 0 else 34
    require is_zero(portfolio, 164, 16) == 1 else 34
    require is_zero(portfolio, 244, 64) == 1 else 34
    require is_zero(portfolio, 2660, 196) == 1 else 34
    require is_zero(portfolio, 9012, 24) == 1 else 34
    require portfolio.deficit == 0 else 34
    require load128(portfolio, 196) == 0 else 34
end
let scale:u128 = 1000000000000
