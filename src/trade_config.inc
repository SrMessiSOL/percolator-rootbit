require market.mode == 0 else 17
require market.group == market.key else 26
require market.stale_slots == 0 else 17
require load8(market, 209) == 0 else 34
require load16(market, 440) == 0 else 34
require load16(market, 446) == 0 else 34
view config = market.config[0] as Engine
    let active_count:u64 = u64(config.slots)
    require active_count == u64(config.max_assets) else 34
    require active_count <= 14 else 34
    let im_rate:u128 = u128(config.im_bps)
    let mm_rate:u128 = u128(config.mm_bps)
    let im_min:u128 = config.im_floor
    let mm_min:u128 = config.mm_floor
endview
let selected:u64 = u64(asset)
require selected < active_count else 24
