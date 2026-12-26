require market.profile_invert <= 1 else 33
require market.confidence <= 10000 else 33
require market.long_fee <= 10000 else 33
require market.short_fee <= 10000 else 33
require market.long_share <= 10000 else 33
require market.short_share <= 10000 else 33
if market.long_fee == 0
    require market.long_share == 0 else 33
end
if market.short_fee == 0
    require market.short_share == 0 else 33
end
require is_zero(market, 1208, 6) == 1 else 33
require market.profile_mode <= 3 else 33
require market.profile_count <= 3 else 33
require market.profile_flags <= 3 else 33
if market.profile_mode != 0
    let mark:u64 = load64(market, 1358)
    let target:u64 = load64(market, 1390)
    require mark > 0 else 33
    require mark <= 1000000000000 else 33
    require target > 0 else 33
    require target <= 1000000000000 else 33
    if market.profile_mode == 3
        require target == mark else 33
        require load64(market, 1374) == 0 else 33
        require load64(market, 1382) == 0 else 33
    else
        require load64(market, 1374) > 0 else 33
    end
end
if market.profile_mode == 1
    require market.profile_count > 0 else 33
    require load64(market, 1342) > 0 else 33
    require load64(market, 1350) > 0 else 33
    require is_zero(market, 1414, 32) == 0 else 33
    if market.profile_count == 1
        require market.profile_flags == 0 else 33
        require is_zero(market, 1446, 64) == 1 else 33
    else
        require is_zero(market, 1446, 32) == 0 else 33
        if load128(market, 1414) == load128(market, 1446)
            require load128(market, 1430) != load128(market, 1462) else 33
        end
        if market.profile_count == 2
            require market.profile_flags <= 1 else 33
            require is_zero(market, 1478, 32) == 1 else 33
        else
            require is_zero(market, 1478, 32) == 0 else 33
            if load128(market, 1414) == load128(market, 1478)
                require load128(market, 1430) != load128(market, 1494) else 33
            end
            if load128(market, 1446) == load128(market, 1478)
                require load128(market, 1462) != load128(market, 1494) else 33
            end
        end
    end
else
    require market.profile_count == 0 else 33
    require market.profile_flags == 0 else 33
    require is_zero(market, 1414, 144) == 1 else 33
    if market.profile_mode != 0
        require market.profile_invert == 0 else 33
        require market.units == 0 else 33
        require market.confidence == 0 else 33
        require load64(market, 1342) == 0 else 33
        require load64(market, 1350) == 0 else 33
    end
end
