# Use fresh book accumulators, never deltas supplied by the caller.
view fresh = tail(market)[selected] as CrankAsset
    let quantity:u128 = fresh.oi_long
    let identity:u64 = fresh.id
    require quantity > 0 else 34
    require quantity <= 100000000000000 else 34
    view mut position = portfolio.legs[0] as ActiveLeg
        require position.enabled == 1 else 34
        require position.instrument == u32(selected) else 34
        require position.id == identity else 34
        require position.weight == quantity else 34
        require position.basis == 1000000000000000 else 34
        require position.epoch == 0 else 34
        require is_zero(position.loss) == 1 else 34
        let side:u8 = position.side
        var k:i128 = fresh.k_long
        var f:i128 = fresh.f_long
        if side == 0
            require position.quantity == i128(quantity) else 34
        else
            require side == 1 else 34
            require position.quantity == 0 - i128(quantity) else 34
            k = fresh.k_short
            f = fresh.f_short
        end
        let denominator:u128 = position.basis * 1000000
