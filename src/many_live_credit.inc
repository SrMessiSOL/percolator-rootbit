# One credit record per instrument. Only the debtor's side can carry
# the backing. Never pool the rounding surplus across instruments.
let funded:u128 = u128(charge) * scale
let face:u128 = u128(gain) * scale
var expected_long:u128 = 0
var expected_short:u128 = 0
var long_epoch:u64 = 0
var short_epoch:u64 = 0
if stage != 0
    if losing_side == 0
        expected_long = funded
        long_epoch = 1
    else
        expected_short = funded
        short_epoch = 1
    end
end
view mut credit = tail(market)[instrument] as ActiveCredit
    require is_zero(credit.social) == 1 else 34
    require is_zero(credit.spent) == 1 else 34
    assigned = assigned + credit.long_budget + credit.short_budget
    require is_zero(credit.long_liens) == 1 else 34
    require is_zero(credit.short_liens) == 1 else 34
    require is_zero(credit.long_other) == 1 else 34
    require is_zero(credit.short_other) == 1 else 34
    require is_zero(credit.reservations) == 1 else 34
    require credit.long_id == instrument + 1 else 34
    require credit.short_id == instrument + 1 else 34
    require is_zero(credit.long_bound..long_exact) == 1 else 34
    require is_zero(credit.short_bound..short_exact) == 1 else 34
    require credit.long_rate == scale else 34
    require credit.short_rate == scale else 34
    require credit.long_fresh == expected_long else 34
    require credit.long_backing == expected_long else 34
    require credit.short_fresh == expected_short else 34
    require credit.short_backing == expected_short else 34
    require credit.long_epoch == long_epoch else 34
    require credit.short_epoch == short_epoch else 34
    require credit.long_state == u8(long_epoch) else 34
    require credit.short_state == u8(short_epoch) else 34
    require credit.long_expiry == long_epoch * expiry else 34
    require credit.short_expiry == short_epoch * expiry else 34
    if stage == 0
        if observed == 1
            if losing_side == 0
                credit.long_fresh = funded
                credit.long_backing = funded
                credit.long_epoch = 1
                credit.long_expiry = expiry
                credit.long_state = 1
            else
                credit.short_fresh = funded
                credit.short_backing = funded
                credit.short_epoch = 1
                credit.short_expiry = expiry
                credit.short_state = 1
            end
        end
    end
    if stage == 1
        if losing_side == 0
            credit.long_bound = face
            credit.long_exact = face
            credit.long_epoch = 2
        else
            credit.short_bound = face
            credit.short_exact = face
            credit.short_epoch = 2
        end
    end
endview
if stage == 1
    view mut origin = portfolio.domains[j] as ActiveSource
        origin.index = u32(2 * instrument + u64(losing_side))
        origin.id = instrument + 1
        origin.bound = face
    endview
end
