# A partial close can restore maintenance only above the proportional
# margin threshold. Probe that endpoint before bisecting the same interval
# as the reference. A negative equity account always closes completely.
var close_q:u64 = quantity
if debt == 0
    if portfolio.capital >= u128(floor)
        let exit_notional:u64 = (floor * 10000 + mm_rate - 1) / mm_rate
        let exit_q:u64 = (exit_notional - 1) * 1000000 / mark + 1
        if exit_q < quantity
            var lo:u64 = 1
            var hi:u64 = quantity - exit_q
            var mid:u64 = hi
            while lo <= hi limit 32
                let projected:u64 = quoted(quantity - mid, mark) * mm_rate / 10000
                var cost:u128 = u128((quoted(mid, mark) * rate + 9999) / 10000)
                if cost > cap
                    cost = cap
                end
                if u128(projected) + cost <= portfolio.capital
                    close_q = mid
                    hi = mid
                else
                    lo = mid + 1
                end
                if lo >= hi
                    break
                end
                mid = lo + (hi - lo) / 2
            done
        end
    end
end
let remaining:u128 = u128(quantity - close_q)
var paid:u128 = u128((quoted(close_q, mark) * rate + 9999) / 10000)
if paid > cap
    paid = cap
end
if paid > portfolio.capital
    paid = portfolio.capital
end
