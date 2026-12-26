# Different views of the same 1,797-byte market slot.
record ActiveCredit pricing:opaque897 social:opaque114 long_budget:u128 short_budget:u128 spent:opaque48 long_bound:u128 long_exact:u128 long_fresh:u128 long_liens:opaque112 long_rate:u128 long_epoch:u64 short_bound:u128 short_exact:u128 short_fresh:u128 short_liens:opaque112 short_rate:u128 short_epoch:u64 long_id:u64 long_backing:u128 long_other:opaque64 long_expiry:u64 long_state:u8 short_id:u64 short_backing:u128 short_other:opaque64 short_expiry:u64 short_state:u8 reservations:opaque144
record ActiveLeg enabled:u8 instrument:u32 id:u64 side:u8 quantity:i128 basis:u128 k:i128 f:i128 epoch:u64 weight:u128 loss:opaque42
record ActiveLedger pnl:i128 reserve:u128 crystallized:u128 residual:opaque32 long_paid:u128 long_received:u128 short_paid:u128 short_received:u128 fees:opaque32
record ActiveSource index:u32 id:u64 bound:u128 encumbered:opaque168
# Floor each component separately, including fractional losses.
fn realized(quantity:u128, delta:i128, denominator:u128) -> i128
    var magnitude:i128 = delta
    if magnitude < 0
        magnitude = 0 - magnitude
    end
    let product:u128 = quantity * u128(magnitude)
    var result:i128 = i128(product / denominator)
    if delta < 0
        result = 0 - result
        if product % denominator != 0
            result = result - 1
        end
    end
    return result
endfn
# Both amounts are atom-aligned. Cancel the common scale before multiplying.
fn support_rate(backed:u128, face:u128) -> u128
    var result:u128 = 1000000000000
    if backed < face
        result = backed * 1000000000000 / face
    end
    return result
endfn
fn margin(amount:u128, rate:u64, minimum:u128) -> u128
    var result:u128 = amount * u128(rate) / 10000
    if result < minimum
        result = minimum
    end
    return result
endfn
