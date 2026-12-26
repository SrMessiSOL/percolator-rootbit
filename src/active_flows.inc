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
