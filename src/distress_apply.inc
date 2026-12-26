# Existing insurance is domain-local. The booked loss changes the peer
# epoch's B numerator and dust, never the unsupplied portfolio's bytes.
var draw:u128 = 0
if debt > 0
    var available:u128 = book.budget_long
    if leg.side == 0
        available = book.budget_short
    end
    draw = debt
    if draw > available
        draw = available
    end
    let residual:u128 = debt - draw
    require residual <= chunk else 47
    let scaled:u128 = residual * 1000000000000000000000
    if leg.side == 1
        book.final_b_long = scaled / leg.weight
        book.dust_long = scaled % leg.weight
        book.spent_long = draw
    else
        portfolio.domain = 1
        book.final_b_short = scaled / leg.weight
        book.dust_short = scaled % leg.weight
        book.spent_short = draw
    end
    portfolio.active = 1
    portfolio.finalized = 1
    portfolio.close_id = 1
    portfolio.market_id = book.id
    portfolio.gross = debt
    portfolio.start = market.current
    portfolio.deadline = market.current + lifetime
    portfolio.insurance = draw
    portfolio.booked = residual
    portfolio.pnl = 0
    market.losses = 0
    require portfolio.insurance + portfolio.booked == portfolio.gross else 34
end
portfolio.capital = portfolio.capital - paid
portfolio.equity = i128(portfolio.capital)
portfolio.deficit = 0
market.total = market.total - paid
market.insurance = market.insurance - draw + paid
market.budget = market.budget - draw + paid
book.budget_long = book.budget_long + paid / 2
book.budget_short = book.budget_short + paid - paid / 2
require market.total + market.insurance + portfolio.crystallized + draw == market.vault else 34
require book.budget_long + book.budget_short == market.budget + draw else 34
book.oi_long = remaining
book.oi_short = remaining
if remaining == 0
    if leg.side == 0
        book.count_long = 0
        book.final_short = book.k_short
        book.k_short = 0
        book.epoch_short = 1
        book.mode_short = 2
    else
        book.count_short = 0
        book.final_long = book.k_long
        book.k_long = 0
        book.epoch_long = 1
        book.mode_long = 2
    end
    book.weight_long = 0
    book.weight_short = 0
    leg.active = 0
    leg.market_id = 0
    leg.side = 0
    leg.quantity = 0
    leg.k = 0
    tally.blockers = 1
    portfolio.bitmap = 0
    portfolio.initial = 0
    portfolio.maintenance = 0
    portfolio.worst = 0
    portfolio.certified_bitmap = 0
else
    # Preserve the peer's original loss weight until it refreshes.
    let factor:u128 = u128(leg.adl) * remaining / leg.weight
    require factor > 0 else 47
    if leg.side == 1
        book.a_long = factor
        if factor < 100000000000000
            book.mode_long = 1
        end
        book.weight_short = remaining
        leg.quantity = 0 - i128(remaining)
    else
        book.a_short = factor
        if factor < 100000000000000
            book.mode_short = 1
        end
        book.weight_long = remaining
        leg.quantity = i128(remaining)
    end
    let value:u64 = quoted(quantity - close_q, mark)
    portfolio.worst = u128(value)
    portfolio.initial = u128(value * im_rate / 10000)
    if portfolio.initial < im_floor
        portfolio.initial = im_floor
    end
    portfolio.maintenance = u128(value * mm_rate / 10000)
    require portfolio.maintenance >= u128(floor) else 34
    require portfolio.maintenance <= portfolio.capital else 34
end
leg.weight = remaining
