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
    require cfg.funding <= 10000 else 33
    if cfg.funding != 0
        require cfg.lifetime <= 170141183460 / cfg.funding else 33
    end
    require cfg.move_bps > 0 else 33
    # If the absolute floor covers the entire notional domain, the
    # monotone loss and clamped fee attain their maximum at 10^20.
    if cfg.mm_floor >= u128(cfg.mm_bps) * 10000000000000000
        # The engine converts the floor endpoint to u128 before clamping.
        if cfg.mm_bps > 0
            if cfg.mm_bps < 10000
                require cfg.mm_floor < endpoint_limit(cfg.mm_bps, 1456) else 33
            end
        end
        let price:u128 = u128(cfg.move_bps) * u128(cfg.dt)
        require price <= 34028236692093846336337 else 33
        let change:u128 = price * 10000000000000000
        require change <= cfg.mm_floor else 33
        let funding_loss:u128 = u128(cfg.dt) * u128(cfg.funding) * 100000000000
        require funding_loss <= cfg.mm_floor - change else 33
        let remaining:u128 = cfg.mm_floor - change - funding_loss
        require cfg.liquidation_min <= remaining else 33
        if cfg.liquidation_cap > remaining
            if cfg.liquidation_bps > 0
                require price + 10000 <= remaining / 1000000000000 / u128(cfg.liquidation_bps) else 33
            end
        end
    else
        require cfg.move_bps <= cfg.mm_bps / cfg.dt else 33
        let loss_rate:u64 = cfg.move_bps * 100000 + cfg.funding
        require cfg.dt <= cfg.mm_bps * 100000 / loss_rate else 33
        var needs_floor:u64 = 0
        if cfg.mm_bps < 10000
            needs_floor = 1
        end
        if cfg.liquidation_bps != 0
            needs_floor = 1
        end
        if cfg.liquidation_min != 0
            needs_floor = 1
        end
        if needs_floor != 0
            let end_floor:u128 = (cfg.mm_floor * 10000 + 9999) / u128(cfg.mm_bps)
            let cost:u128 = end_floor * u128(loss_rate * cfg.dt)
            let allowed:u128 = cfg.mm_floor * 1000000000
            require cost <= allowed else 33
            let slack:u128 = (allowed - cost) / 1000000000
            require cfg.liquidation_min <= slack else 33
            if cfg.liquidation_cap > slack
                let quote:u128 = end_floor * u128(10000 + cfg.move_bps * cfg.dt)
                let worst:u128 = (quote + 9999) / 10000
                require worst * u128(cfg.liquidation_bps) <= slack * 10000 else 33
            end
            let loss_step:u64 = loss_rate * cfg.dt
            # The same sufficient tail bounds as the engine, rounded up in bps.
            let quote_step:u64 = 10000 + cfg.move_bps * cfg.dt
            let loss_bps:u64 = (loss_step + 99999) / 100000
            let fee_bps:u64 = (quote_step * cfg.liquidation_bps + 9999) / 10000
            let linear_bps:u64 = loss_bps + fee_bps
            let first:u128 = end_floor + 1
            var stop:u128 = 100000000000000000001
            if linear_bps < cfg.mm_bps
                let gap:u64 = cfg.mm_bps - linear_bps
                let linear:u64 = (29999 + gap) / gap
                let headroom:u64 = cfg.mm_bps - loss_bps
                # A fee above the whole domain cannot fit at the floor.
                let fixed:u128 = ((cfg.liquidation_min + 2) * 10000 - 1) / u128(headroom) + 1
                stop = u128(linear)
                if fixed > stop
                    stop = fixed
                end
            else
                if loss_bps < cfg.mm_bps
                    let delta:u64 = cfg.mm_bps - loss_bps
                    if cfg.liquidation_cap >= 100000000000000000000
                        require cfg.liquidation_cap + 3 <= endpoint_limit(delta, 1455) else 33
                    else
                        stop = ((cfg.liquidation_cap + 3) * 10000 - 1) / u128(delta) + 1
                    end
                end
            end
            if stop > 100000000000000000001
                stop = 100000000000000000001
            end
            if stop > first
                # A DFS stack stores the direction and width parity at each level.
                var lo:u128 = first
                var hi:u128 = stop - 1
                var path:u64 = 1
                var parity:u64 = 0
                var visits:u64 = 0
                var scan:u64 = 0
                var returning:u64 = 0
                # At most 4096 visits, 4096 returns, 2048 * 65 points and a final pop.
                while path - returning != 0 limit 141313
                    if returning == 1
                        let odd:u128 = u128(parity % 2)
                        let width:u128 = hi - lo
                        if path % 2 == 0
                            lo = hi + 1
                            hi = hi + width + odd
                            path = path + 1
                            returning = 0
                        else
                            lo = hi - (width * 2 + 2 - odd)
                            path = path / 2
                            parity = parity / 2
                        end
                    else
                        var top:u128 = hi
                        var bottom:u128 = lo
                        if scan != 0
                            bottom = hi - u128(scan - 1)
                            top = bottom
                        else
                            visits = visits + 1
                            require visits <= 4096 else 33
                        end
                        let loss_at_n:u128 = ceil_charge(top, u128(loss_step), 1000000000)
                        let basis:u128 = ceil_charge(top, u128(quote_step), 10000)
                        let variable:u128 = ceil_charge(basis, u128(cfg.liquidation_bps), 10000)
                        var charged:u128 = variable
                        if charged < cfg.liquidation_min
                            charged = cfg.liquidation_min
                        end
                        if charged > cfg.liquidation_cap
                            charged = cfg.liquidation_cap
                        end
                        let maintenance:u128 = bottom * u128(cfg.mm_bps) / 10000
                        let total_due:u128 = loss_at_n + charged
                        if scan != 0
                            require total_due <= maintenance else 33
                            scan = scan - 1
                            if scan == 0
                                returning = 1
                            end
                        else
                            if total_due <= maintenance
                                returning = 1
                            else
                                let width_now:u128 = hi - lo
                                if width_now <= 64
                                    scan = u64(width_now) + 1
                                else
                                    path = path * 2
                                    parity = parity * 2 + u64(width_now % 2)
                                    hi = lo + width_now / 2
                                end
                            end
                        end
                    end
                done
            end
        end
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
