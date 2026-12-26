# Reconstruct a dense pair of opposite opening legs from checked account data.
require occupied < active_count else 34
require is_zero(a, 164, 176) == 1 else 34
require is_zero(b, 164, 176) == 1 else 34
var prior_bitmap:u64 = 0
var prior_initial:u128 = 0
var prior_maintenance:u128 = 0
var prior_notional:u128 = 0
for i in 0..16
    view x = a.legs[i] as Leg
        view y = b.legs[i] as Leg
            require x.adl == 1000000000000000 else 35
            require y.adl == 1000000000000000 else 35
            require is_zero(x.adl_high..epoch) == 1 else 35
            require is_zero(y.adl_high..epoch) == 1 else 35
            require is_zero(x.b_snap..stale) == 1 else 35
            require is_zero(y.b_snap..stale) == 1 else 35
            if i < occupied
                require x.active == 1 else 34
                require y.active == 1 else 34
                require x.asset_index == y.asset_index else 34
                let index:u64 = u64(x.asset_index)
                require index < active_count else 34
                for j in 0..i limit 16
                    view previous = a.legs[j] as Leg
                        require x.asset_index != previous.asset_index else 34
                    endview
                done
                let weight:u128 = x.weight
                require weight > 0 else 34
                require weight <= 100000000000000 else 34
                require weight == y.weight else 34
                let plus:u64 = u64(weight)
                let minus:u64 = 18446744073709551615 - plus + 1
                require u64(x.side) + u64(y.side) == 1 else 34
                if x.side == 0
                    require x.basis_low == plus else 34
                    require x.basis_high == 0 else 34
                    require y.basis_low == minus else 34
                    require y.basis_high == 18446744073709551615 else 34
                else
                    require y.basis_low == plus else 34
                    require y.basis_high == 0 else 34
                    require x.basis_low == minus else 34
                    require x.basis_high == 18446744073709551615 else 34
                end
                view book = tail(market)[index] as TradeSlot
                    require book.id == x.market_id else 34
                    require book.id == y.market_id else 34
                    require book.oi_long == weight else 34
                    require book.oi_short == weight else 34
                    require book.weight_long == weight else 34
                    require book.weight_short == weight else 34
                    let value:u128 = ceil_charge(weight, u128(book.effective), 1000000)
                endview
                var im:u128 = value * im_rate / 10000
                if im < im_min
                    im = im_min
                end
                var mm:u128 = value * mm_rate / 10000
                if mm < mm_min
                    mm = mm_min
                end
                prior_initial = prior_initial + im
                prior_maintenance = prior_maintenance + mm
                prior_notional = prior_notional + value
                prior_bitmap = prior_bitmap * 2 + 1
            else
                require is_zero(x.active..basis_high) == 1 else 35
                require is_zero(y.active..basis_high) == 1 else 35
                require x.weight == 0 else 35
                require y.weight == 0 else 35
            end
        endview
    endview
done
require a.bitmap == prior_bitmap else 34
require b.bitmap == prior_bitmap else 34
for block in 0..24
    let origin:u64 = 2660 + block * 256
    require is_zero(a, origin, 256) == 1 else 34
    require is_zero(b, origin, 256) == 1 else 34
done
require is_zero(a, 8804, 128) == 1 else 34
require is_zero(b, 8804, 128) == 1 else 34
require is_zero(a, 9012, 32) == 1 else 34
require is_zero(b, 9012, 32) == 1 else 34
require is_zero(a, 9053, 256) == 1 else 34
require is_zero(b, 9053, 256) == 1 else 34
require is_zero(a, 9309, 102) == 1 else 34
require is_zero(b, 9309, 102) == 1 else 34
require a.initial == prior_initial else 34
require b.initial == prior_initial else 34
require a.maintenance == prior_maintenance else 34
require b.maintenance == prior_maintenance else 34
require a.worst == prior_notional else 34
require b.worst == prior_notional else 34
require a.deficit == 0 else 34
require b.deficit == 0 else 34
require a.certified_bitmap == prior_bitmap else 34
require b.certified_bitmap == prior_bitmap else 34
if occupied == 0
    require a.valid == 0 else 34
    require b.valid == 0 else 34
    require a.equity == 0 else 34
    require b.equity == 0 else 34
else
    require a.valid == 1 else 34
    require b.valid == 1 else 34
    require a.equity == i128(a.capital) else 34
    require b.equity == i128(b.capital) else 34
end
