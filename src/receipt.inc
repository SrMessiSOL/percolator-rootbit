require portfolio.closing <= 1 else 36
require portfolio.finalized <= 1 else 36
require portfolio.canceled <= 1 else 36
require portfolio.side <= 1 else 36
if portfolio.canceled != 0
    require portfolio.closing == 0 else 36
    require portfolio.finalized == 0 else 36
    require portfolio.close_id != 0 else 36
    require u64(portfolio.asset) < load32(market, 498) else 36
    require portfolio.reference <= portfolio.deadline else 36
    require portfolio.support == 0 else 36
    require portfolio.burned == 0 else 36
    require portfolio.insurance == 0 else 36
    require portfolio.booked == 0 else 36
    require portfolio.assigned == 0 else 36
    require portfolio.adl == 0 else 36
    require portfolio.drift == 0 else 36
    require portfolio.residual == portfolio.gross else 36
else
    if portfolio.closing == 0
        require is_zero(portfolio, 9057, 184) == 1 else 36
    else
        require portfolio.close_id != 0 else 36
        require u64(portfolio.asset) < load32(market, 498) else 36
        require portfolio.market_id == load64(market, 1702 + u64(portfolio.asset) * 1797) else 36
        require portfolio.reference <= portfolio.deadline else 36
        require portfolio.support <= portfolio.burned else 36
        let progress:u128 = portfolio.support + portfolio.insurance + portfolio.booked + portfolio.assigned
        let loss_total:u128 = portfolio.gross + portfolio.drift
        require progress <= loss_total else 36
        require portfolio.residual == loss_total - progress else 36
        if portfolio.finalized != 0
            require portfolio.residual == 0 else 36
        else
            require portfolio.adl == 0 else 36
        end
    end
end
