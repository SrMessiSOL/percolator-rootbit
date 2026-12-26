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
