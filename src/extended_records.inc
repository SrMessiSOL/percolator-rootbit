# Multiply a 128-bit limit by bps after splitting it into base-10000 digits.
fn endpoint_limit(bps:u64, remainder:u64) -> u128 = 34028236692093846346337460743176821 * u128(bps) + u128(remainder * bps / 10000)
# Require the product to fit, and round up without adding divisor - 1 to it.
fn ceil_charge(n:u128, rate:u128, divisor:u128) -> u128
    let product:u128 = n * rate
    var quotient:u128 = product / divisor
    if product % divisor != 0
        quotient = quotient + 1
    end
    return quotient
endfn
record Engine max_assets:u16 slots:u32 mm_floor:u128 im_floor:u128 min_h:u64 max_h:u64 mm_bps:u64 im_bps:u64 trade_limit:u64 liquidation_bps:u64 liquidation_cap:u128 liquidation_min:u128 dt:u64 funding:u64 lifetime:u64 move_bps:u64 settlement_limit:u64 close_limit:u64 close_lifetime:u64 cooldown:u64 atoms:u128 fallback_bps:u64 base_rate:u64 kink:u64 first_slope:u64 next_slope:u64 buckets:u8 margin_mode:u8 lien:u8 insurance:u8 recovery:u8 fallback:u8 envelope:u8 revalidate:u8 penalty:u8 refresh:u8 crank:u8
record Payout residual:u128 exact:u128 unpaid:u128 numerator:u128 denominator:u128 slot:u64 halted:u8 finalized:u8
record Wrapper remaining:u128 withdraw_limit:u16 liquidator_share:u16 maintenance_share:u16 long_fee:u16 scale:u32 confidence:u16 short_fee:u16 deposits_only:u8 oracle_mode:u8 leg_count:u8 leg_flags:u8 inverted:u8 pad:u8 free_slots:u16 withdraw_cooldown:u64 insurance_last:u64 max_staleness:u64 soft_stale:u64 mark:u64 last_mark:u64 halflife:u64 min_fee:u64 target:u64 published:u64 feed0lo:u128 feed0hi:u128 feed1lo:u128 feed1hi:u128 feed2lo:u128 feed2hi:u128 prices:opaque24 times:opaque24 policy_count:u16 long_share:u16 short_share:u16 redirect:u16 matcher:u64 next_portfolio:u64
