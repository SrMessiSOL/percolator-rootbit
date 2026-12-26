# An oversized request clamps to the stored quantity without converting it to i128.
var left:u128 = 0
if request < leg.weight
    left = leg.weight - request
end
book.oi_long = left
book.oi_short = left
if left == 0
    if leg.side == 0
        book.count_long = 0
        book.final_short = book.k_short
        book.k_short = 0
        book.a_short = u128(leg.adl)
        book.epoch_short = 1
        book.mode_short = 2
    else
        book.count_short = 0
        book.final_long = book.k_long
        book.k_long = 0
        book.a_long = u128(leg.adl)
        book.epoch_long = 1
        book.mode_long = 2
    end
    book.weight_long = 0
    book.weight_short = 0
    leg.active = 0
    leg.market_id = 0
    leg.side = 0
    leg.quantity = 0
    leg.k = 0
    tally.blockers = 1
    portfolio.bitmap = 0
    portfolio.initial = 0
    portfolio.maintenance = 0
    portfolio.worst = 0
    portfolio.certified_bitmap = 0
else
    let factor:u128 = previous * left / leg.weight
    require factor > 0 else 47
    if leg.side == 0
        book.a_short = factor
        if factor < 100000000000000
            book.mode_short = 1
        end
        book.weight_long = left
        leg.quantity = i128(left)
    else
        book.a_long = factor
        if factor < 100000000000000
            book.mode_long = 1
        end
        book.weight_short = left
        leg.quantity = 0 - i128(left)
    end
    let after:u64 = quote(u64(left), mark)
    require after < before else 82
    portfolio.worst = u128(after)
    portfolio.initial = u128(after * im_rate / 10000)
    if portfolio.initial < im_floor
        portfolio.initial = im_floor
    end
    portfolio.maintenance = u128(after * mm_rate / 10000)
    if portfolio.maintenance < mm_floor
        portfolio.maintenance = mm_floor
    end
    require portfolio.maintenance <= portfolio.capital else 34
end
leg.weight = left
