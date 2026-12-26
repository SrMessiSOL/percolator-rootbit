require now >= market.current else 35
let key_offset:u64 = 1190 + selected * 1797 + 368
require key_matches(market, key_offset, admin) == 1 else 25
require is_zero(market, key_offset, 32) == 0 else 25
view mut profile = tail(market)[selected] as CrankAsset
    require profile.life == 2 else 17
    require profile.id == selected + 1 else 34
    require is_zero(profile.flags) == 1 else 34
    require profile.published == 0 else 34
    require profile.min_fee == 0 else 34
    require profile.oi_long == profile.oi_short else 34
