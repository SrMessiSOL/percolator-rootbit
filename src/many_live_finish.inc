require marked + 1 >= width else 17
var idle_budget:u128 = 0
for idle in 0..slots limit 14
    if stored_mask % 2 == 0
        view inactive = tail(market)[idle] as TradeSlot
            require is_zero(inactive.oi_long..residual) == 1 else 34
            require is_zero(inactive.spent) == 1 else 34
            idle_budget = idle_budget + inactive.budget_long + inactive.budget_short
        endview
        if requested_mask % 2 == 1
            # An observed idle book must still be at its manual opening mark.
            view mut manual = tail(market)[idle] as CrankAsset
                require manual.id == idle + 1 else 34
                require manual.retired == 0 else 34
                require manual.life == 2 else 17
                require manual.mode == 0 else 17
                require is_zero(manual.flags) == 1 else 34
                require manual.target == 1000000 else 17
                require manual.mark == manual.target else 34
                require manual.raw == manual.target else 34
                require manual.effective == manual.target else 34
                require manual.funding_price == manual.target else 34
                require manual.asset_slot == market.current else 34
                require manual.a_long == 1000000000000000 else 34
                require manual.a_short == manual.a_long else 34
                require is_zero(manual.k_long..history) == 1 else 34
                if idle == 0
                    view mirror = market.settings[0] as Wrapper
                        require mirror.oracle_mode == manual.mode else 34
                        require mirror.target == manual.target else 34
                        require mirror.mark == manual.mark else 34
                        require mirror.last_mark == manual.last_mark else 34
                    endview
                end
                manual.asset_slot = now
            endview
        end
    end
    stored_mask = stored_mask / 2
    requested_mask = requested_mask / 2
done
require stored_mask == 0 else 34
require requested_mask == 0 else 24
require idle_budget + assigned == market.budget else 34
if stage == 2
    require portfolio.worst == u128(gross) else 34
    require portfolio.initial == u128(initial) else 34
    require portfolio.maintenance == u128(maintenance) else 34
    require load128(portfolio, 196) == u128(liability) else 34
    if portfolio.capital >= portfolio.maintenance
        # The certificate is current and every stored exposure already
        # carries the new basis. A second observation cannot debit it twice.
        require portfolio.deficit == 0 else 34
    else
        require portfolio.deficit == portfolio.maintenance - portfolio.capital else 34
    end
else
    require portfolio.worst == u128(opening_value) else 34
    require portfolio.initial == u128(opening_im) else 34
    require portfolio.maintenance == u128(opening_mm) else 34
    require portfolio.capital >= portfolio.initial else 34
end
if stage == 0
    require u128(liability) <= portfolio.capital else 17
    portfolio.capital = portfolio.capital - u128(liability)
    market.total = market.total - u128(liability)
    market.backing = u128(liability) * scale
    view mut losses = portfolio.history[0] as ActiveLedger
        losses.crystallized = u128(liability)
    endview
    store64(market.epochs, 0, risk + marked)
    store64(portfolio.epochs, 16, risk + marked)
    if u128(maintenance) > portfolio.capital
        portfolio.deficit = u128(maintenance) - portfolio.capital
    end
else
    require market.backing == u128(liability) * scale else 34
    if stage == 1
        supported = u128(gains)
        require supported <= u128(liability) else 34
        require portfolio.capital + supported >= u128(maintenance) else 17
        view mut profit = portfolio.history[0] as ActiveLedger
            profit.pnl = i128(supported)
        endview
        market.positive = supported
        market.ceiling = supported
        market.ceiling_num = supported * scale
        market.source_claims = supported * scale
        store64(market.epochs, 0, risk + width)
        store64(portfolio.epochs, 16, risk + width)
    end
    if portfolio.deficit > 0
        # Reserve all other legs. Even a one-unit remainder would
        # still require the full maintenance floor on the first leg.
        let cash:u64 = u64(portfolio.capital)
        maintenance = maintenance - first_mm
        initial = initial - first_im
        gross = gross - first_value
        if cash < maintenance + mm_min
            view mut closed = portfolio.legs[0] as ActiveLeg
                view mut reset = tail(market)[first_instrument] as DistressBook
                    if closed.side == 0
                        reset.count_long = 0
                        reset.final_short = reset.k_short
                        reset.k_short = 0
                        reset.epoch_short = 1
                        reset.mode_short = 2
                    else
                        reset.count_short = 0
                        reset.final_long = reset.k_long
                        reset.k_long = 0
                        reset.epoch_long = 1
                        reset.mode_long = 2
                    end
                    reset.oi_long = 0
                    reset.oi_short = 0
                    reset.weight_long = 0
                    reset.weight_short = 0
                endview
                closed.enabled = 0
                closed.id = 0
                closed.instrument = 0
                closed.side = 0
                closed.quantity = 0
                closed.weight = 0
                closed.k = 0
            endview
            portfolio.bitmap = dense - 1
            portfolio.certified_bitmap = dense - 1
            portfolio.deficit = 0
            if maintenance > cash
                portfolio.deficit = u128(maintenance - cash)
            end
            view mut counts = market.counts[0] as Tally
                counts.blockers = 2 * width - 1
            endview
            store64(market.epochs, 0, risk + 1)
            store64(portfolio.epochs, 16, risk + 1)
        else
            # Invert both roundings. The deficit bounds the available
            # margin below first_mm, so the limit is below first_value.
            let available:u64 = cash - maintenance
            let ceiling:u64 = ((available + 1) * 10000 - 1) / mm_rate
            require ceiling < first_value else 34
            let remaining:u64 = ceiling * 1000000 / first_mark
            require remaining > 0 else 17
            require remaining < first_q else 34
            let cost:u64 = (remaining * first_mark + 999999) / 1000000
            require cost <= ceiling else 34
            require (remaining + 1) * first_mark > ceiling * 1000000 else 34
            let factor:u128 = u128(remaining) * 1000000000000000 / u128(first_q)
            require factor >= 100000000000000 else 17
            view mut target = portfolio.legs[0] as ActiveLeg
                view mut reduced = tail(market)[first_instrument] as CrankAsset
                    reduced.oi_long = u128(remaining)
                    reduced.oi_short = u128(remaining)
                    if target.side == 0
                        target.quantity = i128(remaining)
                        reduced.weight_long = u128(remaining)
                        reduced.a_short = factor
                    else
                        target.quantity = 0 - i128(remaining)
                        reduced.weight_short = u128(remaining)
                        reduced.a_long = factor
                    end
                    target.weight = u128(remaining)
                endview
            endview
            gross = gross + cost
            initial = initial + requirement(cost, im_rate, im_min)
            maintenance = maintenance + requirement(cost, mm_rate, mm_min)
            require maintenance <= cash else 34
            portfolio.deficit = 0
        end
    end
end
require market.vault == market.total + market.insurance + u128(liability) else 34
portfolio.worst = u128(gross)
portfolio.initial = u128(initial)
portfolio.maintenance = u128(maintenance)
