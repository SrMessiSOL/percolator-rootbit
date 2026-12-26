require is_zero(market, 48, 32) == 0 else 33
require market.mint != market.secondary else 33
view wrapper = market.settings[0] as Wrapper
    require wrapper.withdraw_limit <= 10000 else 33
    require wrapper.deposits_only <= 1 else 33
    if wrapper.withdraw_limit != 0
        if wrapper.deposits_only == 0
            require wrapper.withdraw_limit < 10000 else 33
            require wrapper.withdraw_cooldown != 0 else 33
        end
    end
    require wrapper.liquidator_share <= 10000 else 33
    require wrapper.maintenance_share <= 10000 else 33
    require wrapper.long_fee <= 10000 else 33
    require wrapper.short_fee <= 10000 else 33
    require wrapper.long_share <= 10000 else 33
    require wrapper.short_share <= 10000 else 33
    require wrapper.confidence <= 10000 else 33
    require wrapper.redirect <= 10000 else 33
    var backing_count:u16 = 0
    if wrapper.long_fee == 0
        require wrapper.long_share == 0 else 33
    else
        backing_count = backing_count + 1
    end
    if wrapper.short_fee == 0
        require wrapper.short_share == 0 else 33
    else
        backing_count = backing_count + 1
    end
    require wrapper.policy_count >= backing_count else 33
    require wrapper.inverted <= 1 else 33
    require wrapper.pad == 0 else 33
    require wrapper.leg_count <= 3 else 33
    require wrapper.leg_flags <= 3 else 33
    require wrapper.oracle_mode <= 3 else 33
    if wrapper.oracle_mode != 0
        require wrapper.mark > 0 else 33
        require wrapper.mark <= 1000000000000 else 33
        require wrapper.target > 0 else 33
        require wrapper.target <= 1000000000000 else 33
    end
    if wrapper.oracle_mode == 1
        require wrapper.leg_count != 0 else 33
        require wrapper.max_staleness != 0 else 33
        require wrapper.soft_stale != 0 else 33
        require is_zero(wrapper.feed0lo..feed0hi) == 0 else 33
        if wrapper.leg_count == 1
            require wrapper.leg_flags == 0 else 33
            require is_zero(wrapper.feed1lo..feed2hi) == 1 else 33
        else
            require is_zero(wrapper.feed1lo..feed1hi) == 0 else 33
            if wrapper.feed0lo == wrapper.feed1lo
                require wrapper.feed0hi != wrapper.feed1hi else 33
            end
            if wrapper.leg_count == 2
                require wrapper.leg_flags <= 1 else 33
                require is_zero(wrapper.feed2lo..feed2hi) == 1 else 33
            else
                require is_zero(wrapper.feed2lo..feed2hi) == 0 else 33
                if wrapper.feed0lo == wrapper.feed2lo
                    require wrapper.feed0hi != wrapper.feed2hi else 33
                end
                if wrapper.feed1lo == wrapper.feed2lo
                    require wrapper.feed1hi != wrapper.feed2hi else 33
                end
            end
        end
    else
        require wrapper.leg_count == 0 else 33
        require wrapper.leg_flags == 0 else 33
        if wrapper.oracle_mode != 0
            require wrapper.inverted == 0 else 33
            require wrapper.scale == 0 else 33
            require wrapper.confidence == 0 else 33
            require wrapper.max_staleness == 0 else 33
            require wrapper.soft_stale == 0 else 33
            require is_zero(wrapper.feed0lo..times) == 1 else 33
            if wrapper.oracle_mode == 2
                require wrapper.halflife != 0 else 33
            else
                require wrapper.mark == wrapper.target else 33
                require wrapper.halflife == 0 else 33
                require wrapper.min_fee == 0 else 33
            end
        end
    end
endview
