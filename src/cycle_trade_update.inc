    require tally.blockers == occupied * 2 else 34
    require is_zero(tally.stale_certificates..stale_accounts) == 1 else 34
    tally.blockers = (occupied - prior_count + next_count) * 2
endview
a.capital = a.capital - paid_a
b.capital = b.capital - paid_b
market.total = market.total - fees
market.insurance = market.insurance + fees
market.budget = market.budget + fees
view mut fill = tail(market)[selected] as TradeSlot
    if size_q > 0
        fill.budget_long = fill.budget_long + paid_a
        fill.budget_short = fill.budget_short + paid_b
    else
        fill.budget_long = fill.budget_long + paid_b
        fill.budget_short = fill.budget_short + paid_a
    end
    fill.oi_long = exposure
    fill.oi_short = exposure
    fill.count_long = next_count
    fill.count_short = next_count
    fill.weight_long = exposure
    fill.weight_short = exposure
endview
# Only clear on a close or a relocation. ADL and inactive fields are already canonical.
if next_count == 0
    dest = 16
end
if previous_leg < 16
    if previous_leg != dest
        view mut old_a = a.legs[previous_leg] as Position
            old_a.active = 0
            old_a.asset_index = 0
            old_a.market_id = 0
            old_a.side = 0
            old_a.quantity = 0
            old_a.weight = 0
        endview
        view mut old_b = b.legs[previous_leg] as Position
            old_b.active = 0
            old_b.asset_index = 0
            old_b.market_id = 0
            old_b.side = 0
            old_b.quantity = 0
            old_b.weight = 0
        endview
    end
end
if dest < 16
    view mut left = a.legs[dest] as Position
        view mut right = b.legs[dest] as Position
            left.active = 1
            right.active = 1
            left.asset_index = u32(asset)
            right.asset_index = u32(asset)
            left.market_id = selected_id
            right.market_id = selected_id
            if next_q < 0
                left.side = 1
                right.side = 0
            else
                left.side = 0
                right.side = 1
            end
            left.quantity = next_q
            right.quantity = 0 - next_q
            left.weight = exposure
            right.weight = exposure
        endview
    endview
end
a.bitmap = next_bitmap
b.bitmap = next_bitmap
a.equity = i128(a.capital)
b.equity = i128(b.capital)
a.initial = initial
b.initial = initial
a.maintenance = maintenance
b.maintenance = maintenance
a.worst = worst
b.worst = worst
a.certified_bitmap = next_bitmap
b.certified_bitmap = next_bitmap
a.valid = 1
b.valid = 1
require a.capital >= initial else 34
require b.capital >= initial else 34
accept
