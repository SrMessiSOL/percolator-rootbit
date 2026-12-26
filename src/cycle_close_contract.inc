require portfolio.magic == market.magic else 29
require portfolio.header == 131088 else 32
require portfolio.version == 1114113 else 26
require portfolio.identity == portfolio.key else 26
require portfolio.authority == owner.key else 25
require market.mode == 1 else 17
let resolved_at:u64 = load64(market, 1059)
var now:u64 = clock_slot()
if now < market.current
    now = market.current
end
require market.current == resolved_at else 34
if now - resolved_at < market.delay
    require owner.is_signer == 1 else 44
end
require market.group == market.key else 26
require portfolio.group == market.key else 26
require portfolio.wallet == owner.key else 26
require portfolio.incarnation != 0 else 34
require portfolio.fee_slot <= resolved_at else 43
require is_zero(market, 112, 16) == 1 else 34
require market.locked == 0 else 17
require market.stress == 0 else 17
require market.stale == 0 else 17
require market.captured == 0 else 17
