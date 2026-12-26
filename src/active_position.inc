    require portfolio.bitmap == 1 else 17
    require portfolio.certified_bitmap == 1 else 17
    require portfolio.valid == 1 else 17
    require portfolio.deficit == 0 else 17
    require portfolio.capital <= market.total else 34
    require is_zero(portfolio, 9053, 256) == 1 else 34
    require is_zero(portfolio, 9309, 102) == 1 else 34
    require load64(portfolio, 9036) == 0 else 34
    for other in 0..15
        let offset:u64 = 500 + other * 144
        require is_zero(portfolio, offset, 30) == 1 else 34
        require load64(portfolio, offset + 30) == 1000000000000000 else 34
        require is_zero(portfolio, offset + 38, 106) == 1 else 34
    done
    for extra in 0..31
        require is_zero(portfolio, 2856 + extra * 196, 196) == 1 else 34
    done
    view prior = tail(market)[selected] as CrankAsset
        require prior.mode == 3 else 17
        require now >= prior.asset_slot else 35
        require now - prior.asset_slot <= segment_limit else 17
        require prior.count_long == 1 else 17
        require prior.weight_long == prior.oi_long else 34
        require prior.weight_short == prior.oi_long else 34
        require is_zero(prior.history) == 1 else 34
        require prior.k_long + prior.k_short == 0 else 34
        require prior.f_long + prior.f_short == 0 else 34
    endview
