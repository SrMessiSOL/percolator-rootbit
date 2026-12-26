# One fully liquidated leg, no debt and a single frozen opposing side.
# Its owner has zero interest. Its still-attached peer captures the final K.
require face == 0 else 34
require profit == 0 else 34
for line in 0..32
    require is_zero(portfolio, 2660 + line * 196, 196) == 1 else 34
done
view mut exited = market.book[0] as ExitBook
    require exited.id == 1 else 34
    let market_id:u64 = exited.id
    require exited.life == 2 else 34
    require exited.effective == exited.raw else 34
    require exited.effective == exited.funding_price else 34
    require exited.asset_slot == market.last_slot else 34
    require exited.a_long == 1000000000000000 else 34
    require exited.a_short == exited.a_long else 34
    require is_zero(exited.f) == 1 else 34
    require is_zero(exited.accrual..oi_short) == 1 else 34
    require is_zero(exited.obligations..losses) == 1 else 34
    require is_zero(exited.spent_long..pending_short) == 1 else 34
    require exited.budget_long + exited.budget_short == market.insurance else 34
    # Domain is the losing side that crystallized the reserve.
    var domain:u64 = 0
    var delta:i128 = exited.final_short
    var blockers:u64 = exited.count_short
    if exited.mode_long == 2
        domain = 1
        delta = exited.final_long
        blockers = exited.count_long
        require exited.mode_short == 0 else 34
        require exited.epoch_long == 1 else 34
        require exited.epoch_short == 0 else 34
        require exited.count_short == 0 else 34
        require exited.final_short == 0 else 34
        require exited.k_long == 0 else 34
        require exited.k_short + delta == 0 else 34
    else
        require exited.mode_short == 2 else 34
        require exited.mode_long == 0 else 34
        require exited.epoch_short == 1 else 34
        require exited.epoch_long == 0 else 34
        require exited.count_long == 0 else 34
        require exited.final_long == 0 else 34
        require exited.k_short == 0 else 34
        require exited.k_long + delta == 0 else 34
    end
    require delta > 0 else 34
    require blockers <= 1 else 34
    view mut peer = portfolio.legs[0] as ClaimLeg
        require u64(peer.active) == portfolio.bitmap else 34
        require peer.adl == 1000000000000000 else 34
        require is_zero(peer.pad..residual) == 1 else 34
        require is_zero(peer.tail) == 1 else 34
        if peer.active == 1
            require blockers == 1 else 34
            require loss == 0 else 34
            require portfolio.valid == 1 else 34
            require portfolio.certified_bitmap == 1 else 34
            require portfolio.capital > 0 else 34
            require peer.market_id == market_id else 34
            require peer.asset_index == 0 else 34
            require peer.weight > 0 else 34
            require peer.weight <= 1000000000 else 34
            if domain == 0
                require peer.side == 1 else 34
                require peer.quantity == 0 - i128(peer.weight) else 34
                exited.count_short = 0
            else
                require peer.side == 0 else 34
                require peer.quantity == i128(peer.weight) else 34
                exited.count_long = 0
            end
            # One integral mark move. Loss rounds up on the original
            # quantity, gain rounds down. Keep any difference in reserves.
            require u128(delta) % 1000000000000000 == 0 else 34
            let product:u128 = peer.weight * u128(delta)
            let earned:u128 = product / 1000000000000000000000
            require earned > 0 else 34
            consume = earned * scale
            let covered:u128 = (product + 999999999999999999999) / 1000000000000000000000
            require covered * scale == market.backing else 34
            amount = amount + earned
            peer.active = 0
            peer.market_id = 0
            peer.side = 0
            peer.quantity = 0
            peer.weight = 0
        else
            require is_zero(peer.active..quantity) == 1 else 34
            require peer.weight == 0 else 34
            if portfolio.capital != 0
                require loss > 0 else 34
                require portfolio.valid == 1 else 34
                require portfolio.certified_bitmap == 0 else 34
            else
                require portfolio.valid == 0 else 34
                require portfolio.fee_slot == resolved_at else 34
            end
        end
    endview
endview
view mut closure = market.counts[0] as Tally
    require closure.blockers == blockers else 34
    require closure.materialized >= 2 else 34
    require is_zero(closure.stale_certificates..stale_accounts) == 1 else 34
    closure.blockers = blockers - portfolio.bitmap
endview
# A consumed source can retain at most the single rounding atom.
view source = market.credits[domain] as Credit
    require source.fresh == market.backing else 34
    require source.exact == 0 else 34
    if blockers == 1
        require source.spent == 0 else 34
        require source.fresh > 0 else 34
    else
        require source.fresh <= scale else 34
        require source.spent > 0 else 34
    end
    if loss > 0
        require loss * scale == source.fresh + source.spent else 34
    end
endview
portfolio.bitmap = 0
portfolio.valid = 0
portfolio.fee_slot = resolved_at
