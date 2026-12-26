var domain:u64 = 0
view mut book = market.book[0] as ClaimBook
    require book.oracle == 3 else 34
    require book.id > 0 else 34
    let market_id:u64 = book.id
    require book.life == 2 else 34
    require book.raw == book.effective else 34
    require book.funding_price == book.effective else 34
    require book.asset_slot == market.last_slot else 34
    require book.a_long == 1000000000000000 else 34
    require book.a_short == book.a_long else 34
    require book.k_long + book.k_short == 0 else 34
    require book.k_long != 0 else 34
    if book.k_long > 0
        domain = 1
    end
    require is_zero(book.accrual) == 1 else 34
    require is_zero(book.obligations) == 1 else 34
    require is_zero(book.residual) == 1 else 34
    require is_zero(book.spent) == 1 else 34
    require book.budget_long + book.budget_short == market.insurance else 34
    require book.count_long <= 1 else 34
    require book.count_short <= 1 else 34
    require book.weight_long == book.oi_long else 34
    require book.weight_short == book.oi_short else 34
    if book.count_long == 0
        require book.weight_long == 0 else 34
    else
        require book.weight_long > 0 else 34
    end
    if book.count_short == 0
        require book.weight_short == 0 else 34
    else
        require book.weight_short > 0 else 34
    end
    let blockers:u64 = book.count_long + book.count_short
    if blockers == 2
        require book.weight_long == book.weight_short else 34
    end
    view mut leg = portfolio.legs[0] as ClaimLeg
        require u64(leg.active) == portfolio.bitmap else 34
        require leg.adl == 1000000000000000 else 34
        require is_zero(leg.pad) == 1 else 34
        require is_zero(leg.residual) == 1 else 34
        require is_zero(leg.tail) == 1 else 34
        if leg.active == 1
            require portfolio.valid == 1 else 34
            require portfolio.certified_bitmap == 1 else 34
            require portfolio.capital > 0 else 34
            require leg.market_id == book.id else 34
            require leg.asset_index == 0 else 34
            require leg.weight > 0 else 34
            require leg.weight <= 100000000000000 else 34
            if leg.side == 0
                require leg.quantity == i128(leg.weight) else 34
                require leg.k == book.k_long else 43
                require book.count_long == 1 else 34
                require leg.weight == book.weight_long else 34
                book.weight_long = 0
                book.oi_long = 0
                book.count_long = 0
            else
                require leg.side == 1 else 34
                require leg.quantity == 0 - i128(leg.weight) else 34
                require leg.k == book.k_short else 43
                require book.count_short == 1 else 34
                require leg.weight == book.weight_short else 34
                book.weight_short = 0
                book.oi_short = 0
                book.count_short = 0
            end
            # One move from zero K, floor positive PnL and ceil the absolute loss.
            if leg.k > 0
                require profit > 0 else 34
                require profit == leg.weight * u128(leg.k) / 1000000000000000000000 else 34
            else
                require profit == 0 else 34
                require loss == ceil_charge(leg.weight, u128(0 - leg.k), 1000000000000000000000) else 34
            end
            leg.active = 0
            leg.market_id = 0
            leg.side = 0
            leg.quantity = 0
            leg.k = 0
            leg.weight = 0
        else
            require is_zero(leg.active..quantity) == 1 else 34
            require leg.k == 0 else 34
            require leg.weight == 0 else 34
            require portfolio.valid == 0 else 34
            require portfolio.fee_slot == resolved_at else 34
            if profit == 0
                require portfolio.capital == 0 else 34
            end
        end
    endview
endview
let remaining:u64 = blockers - portfolio.bitmap
view mut tally = market.counts[0] as Tally
    require tally.blockers == blockers else 34
    require tally.materialized == 2 else 34
    require is_zero(tally.stale_certificates..stale_accounts) == 1 else 34
    tally.blockers = remaining
endview
portfolio.bitmap = 0
portfolio.valid = 0
portfolio.fee_slot = resolved_at
# The first closer may only detach. Until both sides detach, no profit is payable.
