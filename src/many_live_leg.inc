# Engine leg order selects the position to
# reduce regardless of the order of the supplied observation hints.
view mut exposure = portfolio.legs[j] as ActiveLeg
    require exposure.enabled == 1 else 34
    let instrument:u64 = u64(exposure.instrument)
    require instrument < slots else 34
    var stored_bit:u64 = 1
    for shift in 0..instrument limit 14
        stored_bit = stored_bit * 2
    done
    require stored_mask / stored_bit % 2 == 0 else 34
    stored_mask = stored_mask + stored_bit
    let observed:u64 = requested_mask / stored_bit % 2
    if observed == 0
        require stage == 0 else 17
        require j != 0 else 82
    end
    marked = marked + observed
    if j == 0
        first_instrument = instrument
    end
    require exposure.id == instrument + 1 else 34
    require exposure.basis == 1000000000000000 else 34
    require exposure.epoch == 0 else 34
    require exposure.f == 0 else 34
    require is_zero(exposure.loss) == 1 else 34
    require exposure.weight > 0 else 34
    require exposure.weight <= 1000000000 else 17
    let quantity:u64 = u64(exposure.weight)
    if exposure.side == 0
        require exposure.quantity == i128(exposure.weight) else 34
    else
        require exposure.side == 1 else 34
        require exposure.quantity == 0 - i128(exposure.weight) else 34
    end
    view mut book = tail(market)[instrument] as CrankAsset
        require book.life == 2 else 17
        require book.mode == 3 else 17
        require is_zero(book.flags) == 1 else 34
        require book.id == exposure.id else 34
        require book.retired == 0 else 34
        require book.count_long == 1 else 34
        require book.count_short == 1 else 34
        require book.oi_long == exposure.weight else 34
        require book.oi_short == exposure.weight else 34
        require book.weight_long == exposure.weight else 34
        require book.weight_short == exposure.weight else 34
        require book.a_long == exposure.basis else 34
        require book.a_short == exposure.basis else 34
        require is_zero(book.f_long..history) == 1 else 34
        require is_zero(book.obligations) == 1 else 34
        require book.asset_slot == market.current else 34
        require book.funding_price == book.effective else 34
        require book.raw == book.effective else 34
        require book.mark == book.target else 34
        require book.last_mark == now else 17
        require book.good_slot == now else 34
        require book.published == 0 else 34
        require book.halflife == 0 else 34
        require book.min_fee == 0 else 34
        if instrument == 0
            view mirror = market.settings[0] as Wrapper
                require mirror.oracle_mode == book.mode else 34
                require mirror.target == book.target else 34
                require mirror.mark == book.mark else 34
                require mirror.last_mark == book.last_mark else 34
            endview
            require market.good_slot == now else 34
        end
        require book.target > 0 else 34
        require book.target <= 2000000 else 17
        require book.target != 1000000 else 17
        var price:u64 = book.target
        var gap:u64 = 0
        var losing_side:u8 = 0
        if price > 1000000
            losing_side = 1
            gap = price - 1000000
        else
            gap = 1000000 - price
        end
        require gap <= 100 * move_limit else 17
        # Unobserved positions use the committed price for margin.
        if observed == 0
            price = book.effective
            gap = 0
        end
        let movement:i128 = i128(gap) * 1000000000000000
        var next_k:i128 = movement
        if losing_side == 0
            next_k = 0 - movement
        end
        if stage == 0
            require book.effective == 1000000 else 17
            require book.k_long == 0 else 17
            require book.k_short == 0 else 17
            if observed == 1
                book.raw = price
                book.effective = price
                book.funding_price = price
                book.asset_slot = now
                book.k_long = next_k
                book.k_short = 0 - next_k
                revision = revision + 2
            end
        else
            require book.effective == price else 17
            require book.k_long == next_k else 34
            require book.k_short == 0 - next_k else 34
        end
    endview
    if stage == 1
        require exposure.side != losing_side else 17
        require exposure.k == 0 else 17
        exposure.k = movement
    else
        require exposure.side == losing_side else 17
        if stage == 2
            require exposure.k == 0 - movement else 34
        else
            require exposure.k == 0 else 17
            if observed == 1
                exposure.k = 0 - movement
            end
        end
    end
endview
# q <= 10^9 and price <= 2 * 10^6 keep all local products within u64.
let amount:u64 = quantity * gap
let charge:u64 = (amount + 999999) / 1000000
let gain:u64 = amount / 1000000
let notional:u64 = (quantity * price + 999999) / 1000000
if observed == 1
    require gain > 0 else 17
end
opening_value = opening_value + quantity
opening_im = opening_im + requirement(quantity, im_rate, im_min)
opening_mm = opening_mm + requirement(quantity, mm_rate, mm_min)
let im:u64 = requirement(notional, im_rate, im_min)
let mm:u64 = requirement(notional, mm_rate, mm_min)
initial = initial + im
maintenance = maintenance + mm
gross = gross + notional
liability = liability + charge
gains = gains + gain
if j == 0
    first_q = quantity
    first_mark = price
    first_value = notional
    first_mm = mm
    first_im = im
end
