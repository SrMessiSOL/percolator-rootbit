# One credit record per instrument. Only the debtor's side can carry
# the backing. Never pool the rounding surplus across instruments.
var face:u128 = u128(gain) * scale
var rate:u128 = scale
var credit_epoch:u64 = 2
if stage != 1
    if side != losing_side
        charge = 0
        if j == 0
            # The second leg must debit. Its loss cancels this
            # unsupported claim, leaving two epoch changes.
            face = 0
            risk_delta = 3
        else
            require risk_delta == 2 else 17
            rate = 0
            credit_epoch = 1
        end
    end
end
let funded:u128 = u128(charge) * scale
liability = liability + charge
backing = backing + funded
var expected_long:u128 = 0
var expected_short:u128 = 0
var long_epoch:u64 = 0
var short_epoch:u64 = 0
if stage != 0
    if charge != 0
        if losing_side == 0
            expected_long = funded
            long_epoch = 1
        else
            expected_short = funded
            short_epoch = 1
        end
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
    require credit.long_fresh == expected_long else 34
    require credit.long_backing == expected_long else 34
    require credit.short_fresh == expected_short else 34
    require credit.short_backing == expected_short else 34
    require credit.long_state == u8(long_epoch) else 34
    require credit.short_state == u8(short_epoch) else 34
    require credit.long_expiry == long_epoch * expiry else 34
    require credit.short_expiry == short_epoch * expiry else 34
    var long_face:u128 = 0
    var short_face:u128 = 0
    var long_rate:u128 = scale
    var short_rate:u128 = scale
    if stage == 2
        if side != losing_side
            if losing_side == 0
                long_face = face
                long_rate = rate
                long_epoch = credit_epoch
            else
                short_face = face
                short_rate = rate
                short_epoch = credit_epoch
            end
        end
    end
    require credit.long_bound == long_face else 34
    require credit.long_exact == long_face else 34
    require credit.short_bound == short_face else 34
    require credit.short_exact == short_face else 34
    require credit.long_rate == long_rate else 34
    require credit.short_rate == short_rate else 34
    require credit.long_epoch == long_epoch else 34
    require credit.short_epoch == short_epoch else 34
    if side == losing_side
        if stage == 0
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
    else
        if stage != 2
            if losing_side == 0
                credit.long_bound = face
                credit.long_exact = face
                credit.long_epoch = credit_epoch
                credit.long_rate = rate
            else
                credit.short_bound = face
                credit.short_exact = face
                credit.short_epoch = credit_epoch
                credit.short_rate = rate
            end
        end
    end
endview
if side != losing_side
    if face > 0
        gains = gains + gain
        claims = claims + face
        view mut origin = portfolio.domains[sources] as ActiveSource
            if stage == 2
                require origin.index == u32(2 * instrument + u64(losing_side)) else 34
                require origin.id == instrument + 1 else 34
                require origin.bound == face else 34
                require is_zero(origin.encumbered) == 1 else 34
            else
                origin.index = u32(2 * instrument + u64(losing_side))
                origin.id = instrument + 1
                origin.bound = face
            end
        endview
        sources = sources + 1
    end
end
