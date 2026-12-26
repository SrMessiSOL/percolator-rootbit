    require cfg.max_h > 0 else 33
    require cfg.min_h <= cfg.max_h else 33
    require cfg.mm_floor > 0 else 33
    require cfg.mm_floor < cfg.im_floor else 33
    require cfg.mm_bps <= cfg.im_bps else 33
    require cfg.im_bps <= 10000 else 33
    require cfg.trade_limit <= 10000 else 33
    require cfg.liquidation_bps <= 10000 else 33
    require cfg.liquidation_min <= cfg.liquidation_cap else 33
    require cfg.liquidation_cap <= 1000000000000000000000000000000000000 else 33
    require cfg.dt > 0 else 33
    require cfg.lifetime >= cfg.dt else 33
    # Conservative subset of the ordinary envelope. Keep all values in
    # the 64-bit interval and require an empty tail-search interval.
    require cfg.funding == 0 else 33
    require cfg.liquidation_min == 0 else 33
    require cfg.move_bps > 0 else 33
    require cfg.move_bps <= cfg.mm_bps / cfg.dt else 33
    require cfg.mm_floor <= 1000000000 else 33
    if cfg.mm_bps < 10000 + cfg.liquidation_bps
        let step:u64 = cfg.move_bps * cfg.dt
        let endpoint:u64 = (u64(cfg.mm_floor) * 10000 + 9999) / cfg.mm_bps
        let loss_cost:u64 = (endpoint * step + 9999) / 10000
        require loss_cost <= u64(cfg.mm_floor) else 33
        let slack:u64 = u64(cfg.mm_floor) - loss_cost
        if cfg.liquidation_cap > u128(slack)
            let bound:u64 = (endpoint * (10000 + step) + 9999) / 10000
            require bound * cfg.liquidation_bps <= slack * 10000 else 33
        end
        let fee_bps:u64 = ((10000 + step) * cfg.liquidation_bps + 9999) / 10000
        let linear:u64 = step + fee_bps
        require linear < cfg.mm_bps else 33
        require (endpoint + 1) * (cfg.mm_bps - linear) >= 30000 else 33
    end
    require cfg.settlement_limit > 0 else 33
    require cfg.close_limit > 0 else 33
    require cfg.close_lifetime > 0 else 33
    require cfg.cooldown > 0 else 33
    require cfg.atoms > 0 else 33
    require cfg.fallback_bps <= 10000 else 33
    require cfg.kink > 0 else 33
    require cfg.kink < 10000 else 33
    require cfg.base_rate <= 1000000000 else 33
    require cfg.first_slope <= 1000000000 - cfg.base_rate else 33
    require cfg.next_slope <= 1000000000 - cfg.base_rate - cfg.first_slope else 33
    require cfg.buckets == 1 else 33
    require cfg.margin_mode == 1 else 33
    require cfg.lien == 1 else 33
    require cfg.insurance == 1 else 33
    require cfg.recovery == 1 else 33
    require cfg.fallback == 1 else 33
    require cfg.envelope == 1 else 33
    require cfg.revalidate == 1 else 33
    require cfg.penalty == 1 else 33
    require cfg.refresh == 1 else 33
    require cfg.crank == 1 else 33
endview
