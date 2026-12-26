    require now - item.asset_slot <= segment_limit else 17
    if item.raw != item.target
        revision = revision + 1
        item.raw = item.target
    end
    let delta:i128 = (i128(item.target) - i128(item.effective)) * 1000000000000000
    item.k_long = item.k_long + delta
    item.k_short = item.k_short - delta
    item.effective = item.target
    item.funding_price = item.target
    item.asset_slot = now
