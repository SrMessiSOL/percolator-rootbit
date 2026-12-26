# Validate only the selected oracle profile before reading its authority.
let slot_base:u64 = 1190 + index * 1797
view terms = tail(market)[index] as FeeSlot
    require terms.profile_invert <= 1 else 33
    require terms.confidence <= 10000 else 33
    require terms.long_fee <= 10000 else 33
    require terms.short_fee <= 10000 else 33
    require terms.long_share <= 10000 else 33
    require terms.short_share <= 10000 else 33
    if terms.long_fee == 0
        require terms.long_share == 0 else 33
    end
    if terms.short_fee == 0
        require terms.short_share == 0 else 33
    end
    require is_zero(market, slot_base + 18, 6) == 1 else 33
    require terms.profile_mode <= 3 else 33
    require terms.profile_count <= 3 else 33
    require terms.profile_flags <= 3 else 33
    if terms.profile_mode != 0
        let mark:u64 = load64(market, slot_base + 168)
        let target:u64 = load64(market, slot_base + 200)
        require mark > 0 else 33
        require mark <= 1000000000000 else 33
        require target > 0 else 33
        require target <= 1000000000000 else 33
        if terms.profile_mode == 3
            require target == mark else 33
            require load64(market, slot_base + 184) == 0 else 33
            require load64(market, slot_base + 192) == 0 else 33
        else
            require load64(market, slot_base + 184) > 0 else 33
        end
    end
    if terms.profile_mode == 1
        require terms.profile_count > 0 else 33
        require load64(market, slot_base + 152) > 0 else 33
        require load64(market, slot_base + 160) > 0 else 33
        require is_zero(market, slot_base + 224, 32) == 0 else 33
        if terms.profile_count == 1
            require terms.profile_flags == 0 else 33
            require is_zero(market, slot_base + 256, 64) == 1 else 33
        else
            require is_zero(market, slot_base + 256, 32) == 0 else 33
            if load128(market, slot_base + 224) == load128(market, slot_base + 256)
                require load128(market, slot_base + 240) != load128(market, slot_base + 272) else 33
            end
            if terms.profile_count == 2
                require terms.profile_flags <= 1 else 33
                require is_zero(market, slot_base + 288, 32) == 1 else 33
            else
                require is_zero(market, slot_base + 288, 32) == 0 else 33
                if load128(market, slot_base + 224) == load128(market, slot_base + 288)
                    require load128(market, slot_base + 240) != load128(market, slot_base + 304) else 33
                end
                if load128(market, slot_base + 256) == load128(market, slot_base + 288)
                    require load128(market, slot_base + 272) != load128(market, slot_base + 304) else 33
                end
            end
        end
    else
        require terms.profile_count == 0 else 33
        require terms.profile_flags == 0 else 33
        require is_zero(market, slot_base + 224, 144) == 1 else 33
        if terms.profile_mode != 0
            require terms.profile_invert == 0 else 33
            require terms.units == 0 else 33
            require terms.confidence == 0 else 33
            require load64(market, slot_base + 152) == 0 else 33
            require load64(market, slot_base + 160) == 0 else 33
        end
    end
endview
let auth:u64 = slot_base + 24
require is_zero(market, auth, 32) == 0 else 25
require key_matches(market, auth, admin) == 1 else 25
require u64(fee) <= load64(market, 566) else 24
require u64(fee) <= 10000 else 24
