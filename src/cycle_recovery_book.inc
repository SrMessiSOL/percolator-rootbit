# Fresh one-leg debt has already consumed principal. Keep the recovery
# branch separate from a successful one-chunk liquidation.
require market.capacity == 1 else 34
require market.current <= now else 80
require market.locked == 1 else 17
require market.losses == 1 else 34
require market.insurance == market.budget else 34
require market.positive == 0 else 17
require market.backing == portfolio.crystallized * 1000000000000 else 34
require market.vault == market.total + market.insurance + portfolio.crystallized else 34
require portfolio.capital == 0 else 34
require portfolio.reserved == 0 else 34
require portfolio.bitmap == 1 else 34
require portfolio.valid == 1 else 34
require portfolio.certified_bitmap == 1 else 34
let gross_debt:u128 = u128(0 - portfolio.pnl)
require gross_debt == portfolio.deficit else 34
require gross_debt <= 10000000000000000 else 34
view limits = market.config[0] as Engine
    let atoms:u128 = limits.atoms
    let horizon:u64 = limits.close_lifetime
    require limits.funding == 0 else 17
endview
require atoms > 0 else 34
view position = portfolio.legs[0] as DistressLeg
    require position.active == 1 else 36
    require position.asset_index == 0 else 36
    require position.adl == 1000000000000000 else 36
    require is_zero(position.pad) == 1 else 36
    require is_zero(position.residual) == 1 else 36
    require is_zero(position.tail) == 1 else 36
    let units:u128 = position.weight
    require units > 0 else 36
    require units <= 1000000000 else 36
    require position.k < 0 else 36
    let accrued:u128 = u128(0 - position.k) * units
    require (accrued + 999999999999999999999) / 1000000000000000000000 == portfolio.crystallized + gross_debt else 34
    let side:u8 = position.side
    let identity:u64 = position.market_id
    let signed_quantity:i128 = position.quantity
    let snapshot:i128 = position.k
endview
view mut affected = tail(market)[0] as PendingBook
    require affected.life == 5 else 17
    require affected.id == identity else 36
    require affected.oracle == 3 else 17
    require affected.asset_slot == market.current else 46
    require affected.effective == affected.raw else 46
    require affected.k_long + affected.k_short == 0 else 36
    require affected.count_long == 1 else 36
    require affected.count_short == 1 else 36
    require affected.weight_long == units else 36
    require affected.weight_short == units else 36
    require affected.oi_long == units else 36
    require affected.oi_short == units else 36
    require is_zero(affected.f..final_b_short) == 1 else 36
    require is_zero(affected.obligations) == 1 else 36
    require is_zero(affected.dust_long..mode_short) == 1 else 36
    require is_zero(affected.spent_long..pending_short) == 1 else 36
    require affected.budget_long + affected.budget_short == market.budget else 34
    var draw:u128 = affected.budget_long
    if side == 0
        require signed_quantity == i128(units) else 36
        require snapshot == affected.k_long else 46
        draw = affected.budget_short
    else
        require side == 1 else 36
        require signed_quantity == 0 - i128(units) else 36
        require snapshot == affected.k_short else 46
    end
    require gross_debt > draw else 17
    require gross_debt - draw > atoms else 17
    let scaled:u128 = atoms * 1000000000000000000000
    if side == 1
        affected.b_long = scaled / units
        affected.dust_long = scaled % units
        affected.spent_long = draw
        affected.pending_long = 1
    else
        affected.b_short = scaled / units
        affected.dust_short = scaled % units
        affected.spent_short = draw
        affected.pending_short = 1
    end
endview
let unpaid:u128 = gross_debt - draw - atoms
portfolio.active = 1
portfolio.close_id = 1
portfolio.market_id = identity
portfolio.domain = 1 - side
portfolio.gross = gross_debt
portfolio.start = market.current
portfolio.deadline = market.current + horizon
portfolio.insurance = draw
portfolio.booked = atoms
portfolio.remaining = unpaid
portfolio.pnl = 0 - i128(unpaid)
portfolio.valid = 0
market.insurance = market.insurance - draw
market.budget = market.budget - draw
view mut barriers = market.counts[0] as Tally
    require barriers.blockers == 2 else 34
    barriers.blockers = barriers.blockers + 1
endview
require market.vault == market.total + market.insurance + portfolio.crystallized + draw else 34
require portfolio.gross == portfolio.insurance + portfolio.booked + portfolio.remaining else 34
