require market.locked <= 1 else 34
require market.stress <= 1 else 34
require market.stale <= 1 else 34
require market.captured <= 1 else 34
if market.captured == 0
    require is_zero(market, 1100, 90) == 1 else 34
end
require market.next_id > 0 else 34
require market.last_slot <= market.current else 34
require market.last_activation <= market.current else 34
if market.activations == 0
    require market.last_activation == 0 else 34
end
require market.matured <= market.positive else 34
require market.positive <= market.ceiling else 34
require market.source_claims <= market.ceiling_num else 34
require market.ceiling_num >= market.positive * 1000000000000 else 34
require market.ceiling_num <= market.ceiling * 1000000000000 else 34
if market.ceiling > 0
    require market.ceiling_num > (market.ceiling - 1) * 1000000000000 else 34
end
require market.insurance <= market.vault else 34
require market.credit_reserved <= market.insurance else 34
require market.budget <= market.insurance else 34
let senior:u128 = market.total + market.insurance + market.earnings
require senior <= market.vault else 34
require market.backing / 1000000000000 <= market.vault - senior else 34
