# A gain first, then a debit, then a full reset. The first leg must
# have reached its target with no funding, so observing the retired side
# again cannot change the price, rebook any cash or reset its peer twice.
if active_index == 1
    require risk == 4 else 17
    require market.positive == 0 else 17
    require is_zero(portfolio, 356, 30) == 1 else 34
    require load64(portfolio, 386) == 1000000000000000 else 34
    require is_zero(portfolio, 394, 106) == 1 else 34
    var previous:u64 = selected
    view survivor = portfolio.legs[1] as ActiveLeg
        if u64(survivor.instrument) == selected
            previous = u64(other)
        else
            require u64(survivor.instrument) == u64(other) else 17
        end
    endview
    var short_reset:u64 = 0
    view retired = tail(market)[previous] as DistressBook
        require retired.oracle == 3 else 17
        require retired.id == previous + 1 else 34
        require retired.retired == 0 else 34
        require retired.life == 2 else 17
        require retired.raw == retired.effective else 17
        require retired.raw == retired.funding_price else 34
        require retired.asset_slot == now else 34
        require retired.raw > 0 else 34
        require retired.raw <= 2000000 else 17
        require retired.raw != 1000000 else 17
        require retired.a_long == 1000000000000000 else 34
        require retired.a_short == retired.a_long else 34
        require is_zero(retired.f) == 1 else 34
        require is_zero(retired.accrual..oi_short) == 1 else 34
        require is_zero(retired.obligations..losses) == 1 else 34
        require is_zero(retired.spent_long..pending_short) == 1 else 34
        idle_budget = idle_budget + retired.budget_long + retired.budget_short
        if retired.raw > 1000000
            short_reset = 1
            require retired.k_short == 0 else 34
            require retired.final_long == 0 else 34
            require retired.k_long == i128(retired.raw - 1000000) * 1000000000000000 else 34
            require retired.final_short == 0 - retired.k_long else 34
        else
            require retired.k_long == 0 else 34
            require retired.final_short == 0 else 34
            require retired.k_short == i128(1000000 - retired.raw) * 1000000000000000 else 34
            require retired.final_long == 0 - retired.k_short else 34
        end
        require retired.count_short == short_reset else 34
        require retired.count_long == 1 - short_reset else 34
        require retired.epoch_short == retired.count_short else 34
        require retired.epoch_long == retired.count_long else 34
        require retired.mode_short == u8(2 * retired.count_short) else 34
        require retired.mode_long == u8(2 * retired.count_long) else 34
    endview
    view closed_price = tail(market)[previous] as CrankAsset
        require closed_price.mark == closed_price.target else 34
        require closed_price.target == closed_price.raw else 17
        if closed_price.last_mark != now
            require closed_price.last_mark + 1 == now else 17
        end
        require closed_price.good_slot == closed_price.last_mark else 34
        require is_zero(closed_price.flags) == 1 else 34
    endview
    view closed_credit = tail(market)[previous] as ActiveCredit
        require is_zero(closed_credit.long_bound..long_liens) == 1 else 34
        require is_zero(closed_credit.short_bound..short_liens) == 1 else 34
        require closed_credit.long_rate == scale else 34
        require closed_credit.short_rate == scale else 34
        require closed_credit.long_epoch == 2 * (1 - short_reset) else 34
        require closed_credit.short_epoch == 2 * short_reset else 34
        require closed_credit.long_id == previous + 1 else 34
        require closed_credit.short_id == previous + 1 else 34
        require is_zero(closed_credit.long_backing..long_state) == 1 else 34
        require is_zero(closed_credit.short_backing..short_state) == 1 else 34
        require is_zero(closed_credit.reservations) == 1 else 34
    endview
end
