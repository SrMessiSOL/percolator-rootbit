require market.mode == 0 else 17
require market.group == market.key else 26
require market.stale_slots == 0 else 17
require market.locked == 0 else 17
require market.stress == 0 else 17
require is_zero(market, 981, 16) == 1 else 17
require is_zero(market, 1056, 2) == 1 else 17
require market.positive == 0 else 17
require market.vault == market.insurance + market.total else 34
require market.budget == market.insurance else 34
require market.vault <= 10000000000000000 else 34
let selected:u64 = u64(asset)
let now:u64 = clock_slot()
view cfg = market.config[0] as Engine
    require cfg.slots <= market.capacity else 33
    require cfg.slots == u32(cfg.max_assets) else 34
    require cfg.slots <= 14 else 34
    require selected < u64(cfg.slots) else 24
    let segment_limit:u64 = cfg.dt
    let rate_limit:u64 = cfg.funding
    let move_limit:u64 = cfg.move_bps
endview
require segment_limit > 0 else 34
require segment_limit <= 1000000000 else 34
require rate_limit <= 10000 else 34
require move_limit > 0 else 34
require move_limit <= 10000 else 34
