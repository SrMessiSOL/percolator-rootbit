view target = tail(market)[selected] as TradeSlot
    let selected_id:u64 = target.id
    let effective:u128 = u128(target.effective)
    let prior_count:u64 = target.count_long
endview
let next_q:i128 = previous_q + size_q
require next_q <= 100000000000000 else 36
require next_q >= -100000000000000 else 36
var absolute:i128 = next_q
if next_q < 0
    absolute = 0 - next_q
end
let exposure:u128 = u128(absolute)
# Fees are assessed once on the trade, including a reversal through zero.
let traded:u128 = ceil_charge(magnitude, effective, 1000000)
let quoted:u128 = ceil_charge(traded, u128(fee_bps), 10000)
var paid_a:u128 = quoted
var paid_b:u128 = quoted
if paid_a > a.capital
    paid_a = a.capital
end
if paid_b > b.capital
    paid_b = b.capital
end
let fees:u128 = paid_a + paid_b
# Remove the old contribution before adding risk for the remaining position.
var initial:u128 = prior_initial - previous_im
var maintenance:u128 = prior_maintenance - previous_mm
var worst:u128 = prior_notional - previous_value
var next_count:u64 = 0
var next_bitmap:u64 = prior_bitmap - previous_bit
var dest:u64 = previous_leg
var dest_bit:u64 = previous_bit
if next_q != 0
    next_count = 1
    let remaining:u128 = ceil_charge(exposure, effective, 1000000)
    initial = initial + margin_for(remaining, im_rate, im_min)
    maintenance = maintenance + margin_for(remaining, mm_rate, mm_min)
    worst = worst + remaining
    # Same-side resizes never move. A reversal releases the old slot first.
    if first_free < previous_leg
        if previous_q >= 0
            if next_q < 0
                dest = first_free
                dest_bit = free_bit
            end
        end
        if previous_q <= 0
            if next_q > 0
                dest = first_free
                dest_bit = free_bit
            end
        end
    end
    require dest < 16 else 34
    next_bitmap = next_bitmap + dest_bit
end
