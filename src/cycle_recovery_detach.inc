# A manual leg with no outstanding K, F or B can detach without token movement.
require portfolio.pnl == 0 else 17
require portfolio.crystallized == 0 else 17
require market.locked == 0 else 17
require market.losses == 0 else 17
require market.insurance + market.total == market.vault else 34
require market.budget == market.insurance else 34
require market.positive == 0 else 17
require market.backing == 0 else 17
require is_zero(portfolio, 164, 176) == 1 else 34
for domain in 0..32
    require is_zero(portfolio, 2660 + domain * 196, 196) == 1 else 34
done
var mask:u64 = 0
var bit:u64 = 1
var removed:u64 = 0
for slot in 0..16
    view mut leg = portfolio.legs[slot] as DistressLeg
        require leg.adl == 1000000000000000 else 36
        require is_zero(leg.pad..residual) == 1 else 36
        require is_zero(leg.tail) == 1 else 36
        if leg.active == 0
            require is_zero(leg.active..quantity) == 1 else 36
            require leg.weight == 0 else 36
        else
            require leg.active == 1 else 36
            require u64(leg.asset_index) < slots else 36
            mask = mask + bit
            if leg.asset_index == u32(asset)
                require removed == 0 else 36
                require leg.weight > 0 else 36
                require leg.weight <= 100000000000000 else 36
                view mut book = tail(market)[index] as TradeSlot
                    require book.life == 5 else 17
                    require book.id == leg.market_id else 36
                    require is_zero(book.rules) == 1 else 34
                    require book.raw == book.effective else 34
                    require book.funding_price == book.effective else 34
                    require book.a_long == u128(leg.adl) else 36
                    require book.a_short == u128(leg.adl) else 36
                    require is_zero(book.accumulators) == 1 else 36
                    require is_zero(book.obligations) == 1 else 36
                    require is_zero(book.residual) == 1 else 36
                    if leg.side == 0
                        require leg.quantity == i128(leg.weight) else 36
                        require book.count_long == 1 else 36
                        require book.oi_long == leg.weight else 36
                        require book.weight_long == leg.weight else 36
                        book.oi_long = 0
                        book.count_long = 0
                        book.weight_long = 0
                    else
                        require leg.side == 1 else 36
                        require leg.quantity == 0 - i128(leg.weight) else 36
                        require book.count_short == 1 else 36
                        require book.oi_short == leg.weight else 36
                        require book.weight_short == leg.weight else 36
                        book.oi_short = 0
                        book.count_short = 0
                        book.weight_short = 0
                    end
                endview
                leg.active = 0
                leg.asset_index = 0
                leg.market_id = 0
                leg.side = 0
                leg.quantity = 0
                leg.weight = 0
                removed = bit
            end
        end
    endview
    bit = bit * 2
done
require mask == portfolio.bitmap else 36
require removed > 0 else 36
portfolio.bitmap = mask - removed
portfolio.valid = 0
view mut tally = market.counts[0] as Tally
    require tally.blockers > 0 else 34
    tally.blockers = tally.blockers - 1
endview
