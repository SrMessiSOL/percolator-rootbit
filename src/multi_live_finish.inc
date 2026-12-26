require idle_budget + assigned == market.budget else 34
require portfolio.initial == portfolio.worst else 34
require portfolio.maintenance == portfolio.worst else 34
if stage == 2
    require portfolio.worst == u128(gross) else 34
    require portfolio.capital < portfolio.maintenance else 34
    require portfolio.deficit == portfolio.maintenance - portfolio.capital else 34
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
    else
        # No fee and 100% maintenance. Invert ceil(q * mark / 10^6)
        # for the first leg after reserving the second leg's requirement.
        let cash:u64 = u64(portfolio.capital)
        if cash <= second_value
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
            let remaining:u64 = available * 1000000 / first_mark
            require remaining > 0 else 17
            require remaining < first_q else 34
            let cost:u64 = (remaining * first_mark + 999999) / 1000000
            require cost >= minimum else 17
            require cost <= available else 34
            require (remaining + 1) * first_mark > available * 1000000 else 34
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
            gross = cost + second_value
            portfolio.deficit = 0
        end
    end
end
require market.vault == market.total + market.insurance + u128(liability) else 34
portfolio.worst = u128(gross)
portfolio.initial = u128(gross)
portfolio.maintenance = u128(gross)
