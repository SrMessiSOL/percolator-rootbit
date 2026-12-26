var oracle_epoch:u64 = load64(market, 1021)
var funding_epoch:u64 = load64(market, 1029)
let prior_oracle:u64 = load64(portfolio, 9012)
let prior_funding:u64 = load64(portfolio, 9020)
var funding_active:u8 = 0
view mut item = tail(market)[selected] as CrankAsset
    require item.life == 2 else 17
    require item.id == selected + 1 else 34
    require item.oi_long == item.oi_short else 34
    require item.count_long == item.count_short else 34
    require item.effective > 0 else 34
    require item.effective <= 1000000000000 else 34
    require item.funding_price == item.effective else 34
    require item.a_long == 1000000000000000 else 34
    require item.a_short == 1000000000000000 else 34
    require is_zero(item.flags) == 1 else 34
    require is_zero(item.obligations) == 1 else 34
    if item.mode == 3
        require now >= item.asset_slot else 35
        require item.mark == item.target else 34
        require item.mark <= 1000000000000 else 34
        require item.mark > 0 else 34
    else
        require item.mode == 0 else 34
        require item.effective == item.target else 34
    end
    require now >= market.current else 34
    require now >= item.asset_slot else 34
    var elapsed:u64 = now - item.asset_slot
    if elapsed > segment_limit
        elapsed = segment_limit
    end
    if item.raw != item.target
        oracle_epoch = oracle_epoch + 1
        item.raw = item.target
    end
    let old:u64 = item.effective
    var next_price:u64 = item.target
    if item.oi_long != 0
        let movement:u128 = u128(old) * u128(move_limit) * u128(elapsed) / 10000
        if item.target > old
            if u128(item.target - old) > movement
                next_price = old + u64(movement)
            end
        else
            if u128(old - item.target) > movement
                next_price = old - u64(movement)
            end
        end
        if next_price != old
            oracle_epoch = oracle_epoch + 1
        end
    end
    let k_delta:i128 = (i128(next_price) - i128(old)) * 1000000000000000
    item.k_long = item.k_long + k_delta
    item.k_short = item.k_short - k_delta
    # A newer mark cannot earn funding for time preceding its publication.
    if item.mode == 3
        if item.oi_long != 0
            if item.last_mark <= item.asset_slot
                if elapsed > 0
                    var gap:u64 = 0
                    if item.target > next_price
                        gap = item.target - next_price
                    else
                        gap = next_price - item.target
                    end
                    var rate:u128 = u128(gap) * 1000000000 / u128(next_price)
                    if rate > u128(rate_limit)
                        rate = u128(rate_limit)
                    end
                    if rate != 0
                        funding_active = 1
                        funding_epoch = funding_epoch + 1
                        let numerator:u128 = rate * u128(elapsed) * u128(next_price)
                        # Rust floors signed funding, including fractional losses.
                        var funding:i128 = i128(numerator / 1000000000)
                        if item.target < next_price
                            funding = 0 - i128((numerator + 999999999) / 1000000000)
                        end
                        let carry:i128 = funding * 1000000000000000
                        item.f_long = item.f_long - carry
                        item.f_short = item.f_short + carry
                    end
                end
            end
        end
    end
    item.effective = next_price
    item.funding_price = next_price
    var through:u64 = item.asset_slot + elapsed
    # A stale empty portfolio refreshes before the engine attempts a second
    # accrual with the *same* observation. With no protective progress, a
    # second funding change returns NonProgress and leaves the first intact.
    var refresh:u8 = 0
    if portfolio.valid == 0
        refresh = 1
    end
    if prior_oracle != oracle_epoch
        refresh = 1
    end
    if prior_funding != funding_epoch
        refresh = 1
    end
    if refresh == 1
        if funding_active == 0
            if now - through > segment_limit
                through = through + segment_limit
            else
                through = now
            end
        end
    end
    item.asset_slot = through
endview
market.current = now
market.last_slot = through
market.stale = 0
if through < now
    market.stale = 1
end
store64(market.rates, 0, oracle_epoch)
store64(market.rates, 8, funding_epoch)
store64(portfolio.epochs, 0, oracle_epoch)
store64(portfolio.epochs, 8, funding_epoch)
