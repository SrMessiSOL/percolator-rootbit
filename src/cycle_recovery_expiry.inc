# A committed pending forfeit has an invalid health certificate and a
# previously booked chunk. Recheck its outstanding claim and domain barrier.
require portfolio.magic == market.magic else 29
require portfolio.header == 131088 else 32
require portfolio.group == market.key else 26
require portfolio.identity == portfolio.key else 26
require portfolio.version == 1114113 else 26
require portfolio.incarnation != 0 else 26
require market.capacity == 1 else 34
require market.group == market.key else 26
require market.locked == 1 else 17
require market.losses == 1 else 34
require market.stress == 0 else 17
require market.stale == 0 else 17
require portfolio.active == 1 else 17
require portfolio.capital == 0 else 34
require portfolio.bitmap == 1 else 34
require portfolio.finalized == 0 else 17
require portfolio.canceled == 0 else 17
require portfolio.close_id == 1 else 17
require portfolio.asset_index == 0 else 17
require portfolio.valid == 0 else 17
require portfolio.remaining > 0 else 17
require portfolio.pnl == 0 - i128(portfolio.remaining) else 34
require portfolio.gross == portfolio.insurance + portfolio.booked + portfolio.remaining else 34
require portfolio.gross == portfolio.deficit else 34
require market.backing == portfolio.crystallized * 1000000000000 else 34
require market.vault == market.total + market.insurance + portfolio.crystallized + portfolio.insurance else 34
require market.budget == market.insurance else 34
require load64(market, 941) == 3 else 34
view limits = market.config[0] as Engine
    require portfolio.deadline == portfolio.start + limits.close_lifetime else 34
    require portfolio.booked == limits.atoms else 34
endview
view position = portfolio.legs[0] as DistressLeg
    require position.active == 1 else 36
    require position.asset_index == 0 else 36
    require position.market_id == portfolio.market_id else 36
    require position.side <= 1 else 36
    require portfolio.domain == 1 - position.side else 17
    let units:u128 = position.weight
endview
require units > 0 else 36
let scaled:u128 = portfolio.booked * 1000000000000000000000
view affected = tail(market)[0] as PendingBook
    require affected.life == 5 else 17
    require affected.id == portfolio.market_id else 17
    require affected.budget_long + affected.budget_short == market.budget + portfolio.insurance else 34
    if portfolio.domain == 0
        require affected.pending_long == 1 else 17
        require affected.pending_short == 0 else 17
        require affected.spent_long == portfolio.insurance else 34
        require affected.spent_short == 0 else 34
        require affected.b_long == scaled / units else 34
        require affected.dust_long == scaled % units else 34
    else
        require affected.pending_short == 1 else 17
        require affected.pending_long == 0 else 17
        require affected.spent_short == portfolio.insurance else 34
        require affected.spent_long == 0 else 34
        require affected.b_short == scaled / units else 34
        require affected.dust_short == scaled % units else 34
    end
endview
if market.mode == 0
    require market.recovering == 0 else 17
    require market.reason == 0 else 17
    require portfolio.start == market.current else 17
    let now:u64 = clock_slot()
    require now > portfolio.deadline else 17
    market.current = now
    market.recovering = 1
    market.reason = 4
    market.mode = 2
else
    require market.mode == 2 else 17
    require market.recovering == 1 else 17
    require market.reason == 4 else 17
    require market.current > portfolio.deadline else 17
end
