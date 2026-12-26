# The early wrapper path admits expired outstanding closes, never finalized ones.
require debt > 0 else 17
require portfolio.finalized == 0 else 17
require portfolio.canceled == 0 else 17
require portfolio.close_id > 0 else 17
require portfolio.asset_index == 0 else 17
require portfolio.market_id == book.id else 17
require portfolio.gross == debt else 17
require portfolio.remaining == debt else 17
require portfolio.start == market.current else 17
require portfolio.deadline == portfolio.start + lifetime else 17
if leg.side == 1
    require portfolio.domain == 0 else 17
    require book.pending_long == 1 else 17
    require book.pending_short == 0 else 17
else
    require portfolio.domain == 1 else 17
    require book.pending_long == 0 else 17
    require book.pending_short == 1 else 17
end
let now:u64 = clock_slot()
require now > portfolio.deadline else 17
market.current = now
market.recovering = 1
market.reason = 4
market.mode = 2
