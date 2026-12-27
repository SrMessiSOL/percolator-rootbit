require idle_budget + assigned == market.budget else 34
require portfolio.initial == portfolio.worst else 34
require portfolio.maintenance == portfolio.worst else 34
if stage == 2
    require market.positive == u128(gains) else 34
    require load64(market, 1029) == funding_epoch else 34
    require load64(portfolio, 9020) == funding_epoch else 34
    if active_index == 0
        require risk == risk_delta else 34
        if rate_limit != 0
            if risk_delta == 2
                require gains > 0 else 17
            end
        end
    end
    if gains == 0
        require is_zero(portfolio, 2660, 196) == 1 else 34
    end
    view ledger = portfolio.history[0] as ActiveLedger
        require ledger.pnl == i128(gains) else 34
        require ledger.long_received == u128(received_long) else 34
        require ledger.short_received == u128(received_short) else 34
        require ledger.long_paid == u128(paid_long) else 34
        require ledger.short_paid == u128(paid_short) else 34
    endview
    require portfolio.worst == u128(gross) else 34
    if portfolio.capital < portfolio.maintenance
        require portfolio.deficit == portfolio.maintenance - portfolio.capital else 34
    else
        require portfolio.deficit == 0 else 34
    end
    require load128(portfolio, 196) == u128(liability) else 34
else
    require portfolio.worst == u128(opening_value) else 34
    require portfolio.capital >= portfolio.initial else 34
end
if stage != 2
    # Funded observations here are mixed only. There can be at most
    # one payment and one receipt in the target's funding ledger.
    if rate_limit != 0
        if risk_delta == 2
            require gains > 0 else 17
        end
    end
    view mut profit = portfolio.history[0] as ActiveLedger
        profit.pnl = i128(gains)
        profit.long_paid = u128(paid_long)
        profit.short_paid = u128(paid_short)
        profit.long_received = u128(received_long)
        profit.short_received = u128(received_short)
    endview
    market.positive = u128(gains)
    market.ceiling = u128(gains)
    market.ceiling_num = claims
    market.source_claims = claims
    let next_risk:u64 = risk + risk_delta
    store64(market.epochs, 0, next_risk)
    store64(portfolio.epochs, 16, next_risk)
end
if stage == 0
    require u128(liability) <= portfolio.capital else 17
    portfolio.capital = portfolio.capital - u128(liability)
    market.total = market.total - u128(liability)
    market.backing = backing
    view mut losses = portfolio.history[0] as ActiveLedger
        losses.crystallized = u128(liability)
    endview
    if u128(gross) > portfolio.capital
        portfolio.deficit = u128(gross) - portfolio.capital
    end
else
    require market.backing == backing else 34
    if stage == 1
        supported = u128(gains)
        require supported <= u128(liability) else 34
        require portfolio.capital + supported >= u128(gross) else 17
    end
    if portfolio.deficit > 0
        # Reserve all other legs before resizing the first surviving leg.
        let cash:u64 = u64(portfolio.capital)
        if cash <= second_value
            require active_index == 0 else 17
            require first_unsettled == 0 else 17
            # Even closing the first leg cannot leave spare margin.
            # Preserve the second leg, any deficit and the peer's
            # pre-reset K. The peer is not among the writable accounts.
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
            portfolio.bitmap = 2
            portfolio.certified_bitmap = 2
            gross = second_value
            portfolio.deficit = u128(second_value - cash)
            view mut counts = market.counts[0] as Tally
                counts.blockers = 3
            endview
            store64(market.epochs, 0, risk + 1)
            store64(portfolio.epochs, 16, risk + 1)
        else
            let available:u64 = cash - second_value
            # Invert the sum of two upward-rounded components. The
            # combined price gives an upper bound. Check both components
            # separately and verify maximality at the adjacent quantity.
            var remaining:u64 = available * 1000000 / (first_mark + first_lag)
            for step_back in 0..2
                if (remaining * first_mark + 999999) / 1000000 + (remaining * first_lag + 999999) / 1000000 > available
                    remaining = remaining - 1
                end
            done
            require remaining > 0 else 17
            require remaining < first_q else 34
            let live_cost:u64 = (remaining * first_mark + 999999) / 1000000
            let cost:u64 = live_cost + (remaining * first_lag + 999999) / 1000000
            require live_cost >= minimum else 17
            require cost <= available else 34
            require ((remaining + 1) * first_mark + 999999) / 1000000 + ((remaining + 1) * first_lag + 999999) / 1000000 > available else 34
            let factor:u128 = u128(remaining) * 1000000000000000 / u128(first_q)
            require factor >= 100000000000000 else 17
            view mut target = portfolio.legs[active_index] as ActiveLeg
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
            gross = cost + second_value
            portfolio.deficit = 0
        end
    end
end
require market.vault == market.total + market.insurance + u128(liability) else 34
portfolio.worst = u128(gross)
portfolio.initial = u128(gross)
portfolio.maintenance = u128(gross)
