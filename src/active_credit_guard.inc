var risk:u64 = load64(market, 981)
view mut credit = tail(market)[selected] as ActiveCredit
    require is_zero(credit.social) == 1 else 34
    require is_zero(credit.long_liens) == 1 else 34
    require is_zero(credit.short_liens) == 1 else 34
    require is_zero(credit.long_other) == 1 else 34
    require is_zero(credit.short_other) == 1 else 34
    require is_zero(credit.reservations) == 1 else 34
    require credit.long_id == identity else 34
    require credit.short_id == identity else 34
    require credit.long_exact == credit.long_bound else 34
    require credit.short_exact == credit.short_bound else 34
    require credit.long_backing == credit.long_fresh else 34
    require credit.short_backing == credit.short_fresh else 34
    require credit.long_fresh + credit.short_fresh == market.backing else 34
    require credit.long_bound + credit.short_bound == market.source_claims else 34
