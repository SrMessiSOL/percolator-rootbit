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
        let price_flow:i128 = realized(quantity, k - position.k, denominator)
        let funding_flow:i128 = realized(quantity, f - position.f, denominator)
        let flow:i128 = price_flow + funding_flow
        position.k = k
        position.f = f
    endview
endview
view mut ledger = portfolio.history[0] as ActiveLedger
    require ledger.pnl >= 0 else 17
    require ledger.reserve == 0 else 17
    require is_zero(ledger.residual) == 1 else 17
    require is_zero(ledger.fees) == 1 else 17
    let old_pnl:u128 = u128(ledger.pnl)
    let old_loss:u128 = ledger.crystallized
    var side_domain:u8 = side
    var gain:u128 = 0
    var debit:u128 = 0
    if flow < 0
        require old_pnl == 0 else 17
        debit = u128(0 - flow)
        require debit <= portfolio.capital else 17
        ledger.crystallized = old_loss + debit
    else
        gain = u128(flow)
        if old_pnl + gain > 0
            require old_loss == 0 else 17
            side_domain = 1 - side
            ledger.pnl = ledger.pnl + flow
        end
    end
    if side == 0
        require is_zero(ledger.short_paid..short_received) == 1 else 34
        if funding_flow < 0
            ledger.long_paid = ledger.long_paid + u128(0 - funding_flow)
        else
            ledger.long_received = ledger.long_received + u128(funding_flow)
        end
    else
        require is_zero(ledger.long_paid..long_received) == 1 else 34
        if funding_flow < 0
            ledger.short_paid = ledger.short_paid + u128(0 - funding_flow)
        else
            ledger.short_received = ledger.short_received + u128(funding_flow)
        end
    end
endview
let scale:u128 = 1000000000000
let old_backing:u128 = market.backing / scale
let claim:u128 = old_pnl + gain
if claim > 0
    require old_pnl == market.positive else 34
else
    if old_loss != old_backing
        # A fractional move can cost the other portfolio one atom and
        # credit this one zero. Only the opposite domain can hold that
        # backing. This portfolio has neither prior loss nor a new flow.
        require flow == 0 else 34
        require old_loss == 0 else 34
        require market.positive == 0 else 34
        side_domain = 1 - side
    end
end
let domain:u32 = u32(selected * 2 + u64(side_domain))
view mut source = portfolio.domains[0] as ActiveSource
    require is_zero(source.encumbered) == 1 else 34
    require source.bound == old_pnl * scale else 34
    if old_pnl == 0
        require source.index == 0 else 34
        require source.id == 0 else 34
    else
        require source.index == domain else 34
        require source.id == identity else 34
    end
    if gain > 0
        source.index = domain
        source.id = identity
        source.bound = claim * scale
    end
endview
