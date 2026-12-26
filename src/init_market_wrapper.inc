account mint
require tag == 0 else 24
require owned_by_key(mint, "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA") == 1 else 27
require data_len(mint) == 82 else 27
require load32(mint, 0) <= 1 else 27
require load8(mint, 45) == 1 else 27
require load32(mint, 46) <= 1 else 27
require trade_fee <= trade_limit else 34
require assets > 0 else 34
require assets <= 14 else 34
require h_max <= 1000000000000 else 34
require maintenance_fee <= 1000000000000000000000000000000000000 else 34
require initial_price > 0 else 34
require initial_price <= 1000000000000 else 34
require market.magic != 5784119745589622272 else 39
let bytes_for_slots:u64 = data_len(market) - 1190
let capacity:u64 = bytes_for_slots / 1797
require bytes_for_slots == capacity * 1797 else 33
require u64(assets) <= capacity else 33
let now:u64 = clock_slot()
market.magic = 5784119745589622272
market.header = 65552
market.admin = admin.key
market.mint = mint.key
for word in 0..4
    store64(market.secondary, word * 8, 0)
done
market.maintenance_fee = maintenance_fee
market.init_fee = 0
market.trade_fee = trade_fee
market.stale_slots = 0
market.delay = 0
market.good_slot = now
for settings_word in 0..36
    store64(market.settings, settings_word * 8, 0)
done
view mut wrapper = market.settings[0] as Wrapper
    wrapper.mark = initial_price
    wrapper.last_mark = now
    wrapper.halflife = 600
    wrapper.target = initial_price
    wrapper.next_portfolio = 1
endview
market.group = market.key
view mut parameters = market.config[0] as Engine
    parameters.max_assets = assets
    parameters.slots = u32(assets)
    parameters.mm_floor = mm_floor
    parameters.im_floor = im_floor
    parameters.min_h = h_min
    parameters.max_h = h_max
    parameters.mm_bps = mm_bps
    parameters.im_bps = im_bps
    parameters.trade_limit = trade_limit
    parameters.liquidation_bps = liquidation_bps
    parameters.liquidation_cap = cap
    parameters.liquidation_min = minimum
    parameters.dt = dt
    parameters.funding = funding
    parameters.lifetime = lifetime
    parameters.move_bps = move_bps
    parameters.settlement_limit = settlements
    parameters.close_limit = closes
    parameters.close_lifetime = close_lifetime
    parameters.cooldown = 1
    parameters.atoms = atoms
    parameters.fallback_bps = 10000
    parameters.base_rate = 0
    parameters.kink = 8000
    parameters.first_slope = 0
    parameters.next_slope = 0
    parameters.buckets = 1
    parameters.margin_mode = 1
    parameters.lien = 1
    parameters.insurance = 1
    parameters.recovery = 1
    parameters.fallback = 1
    parameters.envelope = 1
    parameters.revalidate = 1
    parameters.penalty = 1
    parameters.refresh = 1
    parameters.crank = 1
endview
market.capacity = u32(capacity)
