require size_q != 0 else 24
require size_q != -170141183460469231731687303715884105728 else 24
var fee_bps:u64 = load64(market, 144)
if requested > fee_bps
    fee_bps = requested
end
require fee_bps <= load64(market, 566) else 24
var delta:i128 = size_q
if size_q < 0
    delta = 0 - size_q
end
let magnitude:u128 = u128(delta)
require magnitude <= 100000000000000 else 34
