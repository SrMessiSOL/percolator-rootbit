if selected == 0
    if good > market.good_slot
        market.good_slot = good
    end
    view mut mirror = market.settings[0] as Wrapper
        mirror.oracle_mode = 1
        mirror.leg_count = 1
        mirror.leg_flags = 0
        mirror.inverted = 0
        mirror.scale = 0
        mirror.confidence = 0
        mirror.max_staleness = max_age
        mirror.soft_stale = soft
        mirror.mark = price
        mirror.last_mark = now
        mirror.halflife = halflife
        mirror.min_fee = 0
        mirror.target = price
        mirror.published = timestamp
        mirror.feed0lo = low
        mirror.feed0hi = high
    endview
    store64(market.settings, 216, price)
    store64(market.settings, 240, timestamp)
end
