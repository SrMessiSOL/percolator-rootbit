# Fresh matched portfolios. Fees have already moved into insurance.
require portfolio.bitmap == dense else 17
require portfolio.certified_bitmap == portfolio.bitmap else 34
require portfolio.valid == 1 else 34
require portfolio.equity == i128(portfolio.capital) else 34
require portfolio.capital <= market.total else 34
require is_zero(portfolio, 164, 32) == 1 else 34
require is_zero(portfolio, 212, 128) == 1 else 34
require is_zero(portfolio, 9053, 256) == 1 else 34
require is_zero(portfolio, 9309, 102) == 1 else 34
require load64(portfolio, 9036) == 0 else 34
let unused:u64 = 16 - width
for spare in 0..unused limit 13
    let offset:u64 = 356 + (width + spare) * 144
    require is_zero(portfolio, offset, 30) == 1 else 34
    require load64(portfolio, offset + 30) == 1000000000000000 else 34
    require is_zero(portfolio, offset + 38, 106) == 1 else 34
done
for block_index in 0..32
    require is_zero(portfolio, 2660 + block_index * 196, 196) == 1 else 34
done
require market.positive == 0 else 17
require load64(market, 1029) == 0 else 34
require is_zero(market, 957, 16) == 1 else 34
require load64(market, 941) == 2 * width else 34
require load64(market, 949) >= 2 else 34
require market.last_slot == market.current else 34
require market.good_slot <= now else 34
require load16(market, 440) == 0 else 34
require load16(market, 446) == 0 else 34
require segment_limit == 1 else 17
require rate_limit == 0 else 17
view config = market.config[0] as Engine
    let slots:u64 = u64(config.slots)
    let mm_rate:u64 = config.mm_bps
    let im_rate:u64 = config.im_bps
    require mm_rate >= move_limit else 34
    require mm_rate <= im_rate else 34
    require im_rate <= 10000 else 34
    require config.im_floor > config.mm_floor else 34
    require config.mm_floor > 0 else 34
    require config.im_floor <= 1000000000 else 17
    let mm_min:u64 = u64(config.mm_floor)
    let im_min:u64 = u64(config.im_floor)
    # Restrict the envelope to the no-fee branch with an empty tail search.
    if mm_rate < 10000
        let endpoint:u64 = (mm_min * 10000 + 9999) / mm_rate
        require endpoint * move_limit <= mm_min * 10000 else 34
        require (endpoint + 1) * (mm_rate - move_limit) >= 30000 else 17
    end
    require config.liquidation_bps == 0 else 17
    require config.liquidation_min == 0 else 17
    require config.max_h >= config.close_lifetime else 17
    require config.max_h >= segment_limit else 17
    let expiry:u64 = now + config.max_h
endview
require highest < slots else 24
var idle_budget:u128 = 0
var unmatched:u64 = requested_mask
for idle in 0..slots limit 14
    if unmatched % 2 == 0
        view inactive = tail(market)[idle] as TradeSlot
            require is_zero(inactive.oi_long..residual) == 1 else 34
            require is_zero(inactive.spent) == 1 else 34
            idle_budget = idle_budget + inactive.budget_long + inactive.budget_short
        endview
    end
    unmatched = unmatched / 2
done
require unmatched == 0 else 24
# Stage 0 marks the losing portfolio. Stage 1 marks the opposite
# portfolio using this backing. Stage 2 revisits the certified debtor.
var stage:u8 = 0
let risk:u64 = load64(market, 981)
if market.backing == 0
    require risk == 0 else 34
    require revision == 0 else 34
    require now - market.current == 1 else 17
else
    require risk == width else 17
    require revision == 2 * width else 17
    require now == market.current else 17
    stage = 1
    if load128(portfolio, 196) > 0
        stage = 2
    end
end
if stage == 2
    require load64(portfolio, 9012) == revision else 34
    require load64(portfolio, 9020) == 0 else 34
    require load64(portfolio, 9028) == risk else 34
else
    require is_zero(portfolio, 9012, 24) == 1 else 34
    require portfolio.deficit == 0 else 34
    require load128(portfolio, 196) == 0 else 34
end
let scale:u128 = 1000000000000
