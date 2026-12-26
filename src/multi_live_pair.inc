# Both positions are live. Engine leg order selects the position to
# reduce regardless of the order of the supplied observation hints.
view mut exposure = portfolio.legs[j] as ActiveLeg
    require exposure.enabled == 1 else 34
    let instrument:u64 = u64(exposure.instrument)
    if instrument != selected
        require instrument == u64(other) else 17
    end
    if j == 0
        first_instrument = instrument
    else
        require instrument != first_instrument else 34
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
        require book.good_slot == book.last_mark else 34
        require book.last_mark <= now else 35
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
            require market.good_slot == book.last_mark else 34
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
        var lag:u64 = 0
        var carry:u64 = 0
        if rate_limit == 0
            require book.last_mark == now else 17
        else
            # The opening price is 10^6. Require both price and rate
            # caps to bind. Only a mark already known at the start
            # of this one-slot interval is eligible for funding.
            let step:u64 = move_limit * 100
            require gap > step else 17
            lag = gap - step
            gap = step
            if losing_side == 0
                price = price + lag
            else
                price = price - lag
            end
            if book.last_mark != now
                require book.last_mark == market.current else 17
                let numerator:u64 = price * rate_limit
                require lag * 1000000000 >= numerator else 17
                carry = numerator / 1000000000
                if losing_side == 0
                    carry = (numerator + 999999999) / 1000000000
                end
                funding_epoch = funding_epoch + 1
            end
        end
        let movement:i128 = i128(gap) * 1000000000000000
        # price <= 2*10^6 and rate <= 10^4 give carry <= 20.
        let funding:i128 = i128(carry * 1000000000000000)
        let loss_k:i128 = 0 - movement
        let paid_f:i128 = 0 - funding
        var next_k:i128 = movement
        var next_f:i128 = paid_f
        if losing_side == 0
            next_k = loss_k
            next_f = funding
        end
        if stage == 0
            require book.effective == 1000000 else 17
            require book.k_long == 0 else 17
            require book.k_short == 0 else 17
            book.raw = book.target
            book.effective = price
            book.funding_price = price
            book.asset_slot = now
            book.k_long = next_k
            book.k_short = 0 - next_k
            book.f_long = next_f
            book.f_short = 0 - next_f
            revision = revision + 2
        else
            require book.effective == price else 17
            require book.k_long == next_k else 34
            require book.k_short == 0 - next_k else 34
        end
    endview
    let side:u8 = exposure.side
    if stage == 2
        require exposure.side == losing_side else 17
        require exposure.k == loss_k else 34
    else
        require exposure.k == 0 else 17
        if side == losing_side
            require stage == 0 else 17
            exposure.k = loss_k
            exposure.f = funding
        else
            exposure.k = movement
            exposure.f = paid_f
        end
    end
endview
# q <= 10^9 and price <= 2 * 10^6 keep all local products within u64.
let amount:u64 = quantity * gap
let transfer:u64 = quantity * carry
let paid:u64 = (transfer + 999999) / 1000000
let received:u64 = transfer / 1000000
var charge:u64 = (amount + 999999) / 1000000 - received
let gain:u64 = amount / 1000000 - paid
let notional:u64 = (quantity * price + 999999) / 1000000
require quantity >= minimum else 17
require notional >= minimum else 17
require gain > 0 else 17
opening_value = opening_value + quantity
gross = gross + notional
if side == losing_side
    gross = gross + (quantity * lag + 999999) / 1000000
end
if transfer > 0
    view mut flows = portfolio.history[0] as ActiveLedger
        if side == losing_side
            if side == 0
                flows.long_received = u128(received)
            else
                flows.short_received = u128(received)
            end
        else
            if side == 0
                flows.long_paid = u128(paid)
            else
                flows.short_paid = u128(paid)
            end
        end
    endview
end
if j == 0
    first_q = quantity
    first_mark = price
else
    second_value = notional
end
