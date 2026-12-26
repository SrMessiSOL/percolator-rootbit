# The packed signed quantity occupies the two basis words in the legacy Leg view.
record Position active:u8 asset_index:u32 market_id:u64 side:u8 quantity:i128 adl:u64 unused:opaque48 weight:u128 tail:opaque42
fn margin_for(value:u128, rate:u128, minimum:u128) -> u128
    var amount:u128 = value * rate / 10000
    if amount < minimum
        amount = minimum
    end
    return amount
endfn
