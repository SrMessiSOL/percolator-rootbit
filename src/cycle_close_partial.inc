var domain:u64 = 0
view mut book = market.book[0] as ExitBook
    require book.oracle == 3 else 34
    require book.id > 0 else 34
    let market_id:u64 = book.id
    require book.life == 2 else 34
    require book.raw == book.effective else 34
    require book.funding_price == book.effective else 34
    require book.asset_slot == market.last_slot else 34
    require book.k_long + book.k_short == 0 else 34
    require book.k_long != 0 else 34
    if book.k_long > 0
        domain = 1
    end
    require is_zero(book.f..final_b_short) == 1 else 34
    require is_zero(book.obligations) == 1 else 34
    require is_zero(book.spent_long..pending_short) == 1 else 34
    require book.budget_long + book.budget_short == market.insurance else 34
    require book.count_long <= 1 else 34
    require book.count_short <= 1 else 34
    let blockers:u64 = book.count_long + book.count_short
    var partial:u8 = 0
    var original:u128 = 0
    if book.a_long != 1000000000000000
        partial = 1
    end
    if book.a_short != 1000000000000000
        partial = 1
    end
    if partial == 1
        # The losing side retains the smaller position at unit A.
        # The peer retains the original basis at the reduced A.
        require face == 0 else 34
        require profit == 0 else 34
        require market.backing > 0 else 34
        require is_zero(book.residual..epoch_short) == 1 else 34
        var left:u128 = 0
        var peer_oi:u128 = 0
        var factor:u128 = 0
        var draining:u8 = 0
        if domain == 0
            require book.a_long == 1000000000000000 else 34
            require book.mode_long == 0 else 34
            left = book.weight_long
            require left == book.oi_long else 34
            require book.count_short == 1 else 34
            original = book.weight_short
            peer_oi = book.oi_short
            factor = book.a_short
            draining = book.mode_short
        else
            require book.a_short == 1000000000000000 else 34
            require book.mode_short == 0 else 34
            left = book.weight_short
            require left == book.oi_short else 34
            require book.count_long == 1 else 34
            original = book.weight_long
            peer_oi = book.oi_long
            factor = book.a_long
            draining = book.mode_long
        end
        require original <= 1000000000 else 34
        require original > peer_oi else 34
        require peer_oi > 0 else 34
        require factor == peer_oi * 1000000000000000 / original else 34
        if factor < 100000000000000
            require draining == 1 else 34
        else
            require draining == 0 else 34
        end
        if blockers == 2
            require left == peer_oi else 34
        else
            require left == 0 else 34
        end
    else
        require is_zero(book.residual..mode_short) == 1 else 34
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
        if blockers == 2
            require book.weight_long == book.weight_short else 34
        end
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
            # After a reduction Rust subtracts the stored basis, even on
            # the peer whose effective interest is lower. Preserve its
            # CounterUnderflow and the whole transaction rollback.
            if partial == 1
                if leg.side == 0
                    require book.oi_long >= leg.weight else 30
                else
                    require book.oi_short >= leg.weight else 30
                end
            end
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
                var basis:u128 = leg.weight
                if partial == 1
                    basis = original
                end
                require loss == ceil_charge(basis, u128(0 - leg.k), 1000000000000000000000) else 34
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
    if partial == 1
        require tally.materialized >= 2 else 34
    else
        require tally.materialized == 2 else 34
    end
    require is_zero(tally.stale_certificates..stale_accounts) == 1 else 34
    tally.blockers = remaining
endview
portfolio.bitmap = 0
portfolio.valid = 0
portfolio.fee_slot = resolved_at
