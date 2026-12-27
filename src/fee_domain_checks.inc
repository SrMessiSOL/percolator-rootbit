let auth:u64 = slot_base + 24
require is_zero(market, auth, 32) == 0 else 25
require key_matches(market, auth, admin) == 1 else 25
require u64(fee) <= load64(market, 566) else 24
require u64(fee) <= 10000 else 24
