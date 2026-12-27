# Both positions are live. Engine leg order selects the position to
# reduce regardless of the order of the supplied observation hints.
view mut exposure = portfolio.legs[j] as ActiveLeg
    require exposure.enabled == 1 else 34
    let instrument:u64 = u64(exposure.instrument)
    if instrument != selected
        require instrument == u64(other) else 17
    end
    if j == active_index
        first_instrument = instrument
    else
        require instrument != first_instrument else 34
    end
    require exposure.id == instrument + 1 else 34
    require exposure.basis == 1000000000000000 else 34
    require exposure.epoch == 0 else 34
    require is_zero(exposure.loss) == 1 else 34
    require exposure.weight > 0 else 34
    require exposure.weight <= 1000000000 else 17
    let quantity:u64 = u64(exposure.weight)
    var original:u128 = exposure.weight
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
        # A completed partial liquidation leaves the peer's original
        # weight with a reduced basis. Reconcile the previous payment
        # against that original weight, and margin against the live one.
        var peer_basis:u128 = 0
        if exposure.side == 0
            require book.weight_long == exposure.weight else 34
            require book.a_long == exposure.basis else 34
            original = book.weight_short
            peer_basis = book.a_short
        else
            require book.weight_short == exposure.weight else 34
            require book.a_short == exposure.basis else 34
            original = book.weight_long
            peer_basis = book.a_long
        end
        if original == exposure.weight
            require peer_basis == exposure.basis else 34
        else
            require stage == 2 else 34
            require j == active_index else 34
            require portfolio.deficit == 0 else 34
            require original > exposure.weight else 34
            require original <= 1000000000 else 17
            require peer_basis == exposure.weight * exposure.basis / original else 34
            require peer_basis >= 100000000000000 else 17
        end
        require is_zero(book.history) == 1 else 34
        require is_zero(book.obligations) == 1 else 34
        require book.asset_slot == market.current else 34
        require book.funding_price == book.effective else 34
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
            # Only a mark known at the start of the one-slot interval
            # with a residual price gap can generate funding.
            let step:u64 = move_limit * 100
            if gap > step
                lag = gap - step
                gap = step
                if losing_side == 0
                    price = price + lag
                else
                    price = price - lag
                end
            end
            if book.last_mark != now
                require book.last_mark + 1 == now else 17
                # Truncate the positive premium to ppb before applying
                # the cap. Either sign can be smaller than the cap.
                var rate_ppb:u64 = lag * 1000000000 / price
                if rate_ppb > rate_limit
                    rate_ppb = rate_limit
                end
                let numerator:u64 = price * rate_ppb
                carry = numerator / 1000000000
                if losing_side == 0
                    carry = (numerator + 999999999) / 1000000000
                end
                if rate_ppb != 0
                    funding_epoch = funding_epoch + 1
                end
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
            require book.raw == book.effective else 34
            require is_zero(book.f_long..f_short) == 1 else 34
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
            require book.raw == book.target else 34
            require book.k_long == next_k else 34
            require book.k_short == 0 - next_k else 34
            require book.f_long == next_f else 34
            require book.f_short == 0 - next_f else 34
        end
    endview
    let side:u8 = exposure.side
    if stage == 2
        if side == losing_side
            require exposure.k == loss_k else 34
            require exposure.f == funding else 34
        else
            require active_index == 0 else 17
            require exposure.k == movement else 34
            require exposure.f == paid_f else 34
        end
    else
        require exposure.k == 0 else 17
        require exposure.f == 0 else 34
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
let amount:u64 = u64(original) * gap
let transfer:u64 = u64(original) * carry
let paid:u64 = (transfer + 999999) / 1000000
let received:u64 = transfer / 1000000
var charge:u64 = (amount + 999999) / 1000000 - received
let gain:u64 = amount / 1000000 - paid
let notional:u64 = (quantity * price + 999999) / 1000000
require u64(original) >= minimum else 17
require notional >= minimum else 17
require gain > 0 else 17
opening_value = opening_value + quantity
gross = gross + notional
var adverse:u64 = 0
if side == losing_side
    adverse = lag
    gross = gross + (quantity * lag + 999999) / 1000000
    if side == 0
        received_long = received
    else
        received_short = received
    end
else
    if side == 0
        paid_long = paid
    else
        paid_short = paid
    end
end
if j == active_index
    first_q = quantity
    first_mark = price
    first_lag = adverse
    first_unsettled = lag
else
    second_value = notional + (quantity * adverse + 999999) / 1000000
end
