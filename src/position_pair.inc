# Require an exact correspondence between occupied market books and paired legs.
require is_zero(a, 164, 176) == 1 else 34
require is_zero(b, 164, 176) == 1 else 34
var prior_bitmap:u64 = 0
var prior_initial:u128 = 0
var prior_maintenance:u128 = 0
var prior_notional:u128 = 0
var first_free:u64 = 16
var free_bit:u64 = 0
var previous_leg:u64 = 16
var previous_bit:u64 = 0
var previous_q:i128 = 0
var previous_value:u128 = 0
var previous_im:u128 = 0
var previous_mm:u128 = 0
var seen:u64 = 0
var bit:u64 = 1
for i in 0..16
    view x = a.legs[i] as Position
        view y = b.legs[i] as Position
            require x.adl == 1000000000000000 else 35
            require y.adl == 1000000000000000 else 35
            require is_zero(x.unused) == 1 else 35
            require is_zero(y.unused) == 1 else 35
            require is_zero(x.tail) == 1 else 35
            require is_zero(y.tail) == 1 else 35
            if x.active == 0
                require is_zero(x.active..quantity) == 1 else 35
                require is_zero(y.active..quantity) == 1 else 35
                require x.weight == 0 else 35
                require y.weight == 0 else 35
                if first_free == 16
                    first_free = i
                    free_bit = bit
                end
            else
                require x.active == 1 else 34
                require y.active == 1 else 34
                require x.asset_index == y.asset_index else 34
                let index:u64 = u64(x.asset_index)
                require index < active_count else 34
                for j in 0..i limit 16
                    view previous = a.legs[j] as Position
                        if previous.active == 1
                            require x.asset_index != previous.asset_index else 34
                        end
                    endview
                done
                let weight:u128 = x.weight
                require weight > 0 else 34
                require weight <= 100000000000000 else 34
                require weight == y.weight else 34
                require u64(x.side) + u64(y.side) == 1 else 34
                if x.side == 0
                    require x.quantity == i128(weight) else 34
                else
                    require x.quantity == 0 - i128(weight) else 34
                end
                require y.quantity == 0 - x.quantity else 34
                view book = tail(market)[index] as TradeSlot
                    require book.id == x.market_id else 34
                    require book.id == y.market_id else 34
                    require book.count_long == 1 else 34
                    require book.oi_long == weight else 34
                    require book.oi_short == weight else 34
                    require book.weight_long == weight else 34
                    require book.weight_short == weight else 34
                    let value:u128 = ceil_charge(weight, u128(book.effective), 1000000)
                endview
                let im:u128 = margin_for(value, im_rate, im_min)
                let mm:u128 = margin_for(value, mm_rate, mm_min)
                if index == selected
                    previous_leg = i
                    previous_bit = bit
                    previous_q = x.quantity
                    previous_value = value
                    previous_im = im
                    previous_mm = mm
                end
                prior_initial = prior_initial + im
                prior_maintenance = prior_maintenance + mm
                prior_notional = prior_notional + value
                prior_bitmap = prior_bitmap + bit
                seen = seen + 1
            end
        endview
    endview
    bit = bit * 2
done
require seen == occupied else 34
