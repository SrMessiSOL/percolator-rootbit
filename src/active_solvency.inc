    require is_zero(market, 1056, 2) == 1 else 17
    require market.stale == 0 else 17
    require market.losses == 0 else 17
    require load64(market, 989) == 0 else 17
    require market.budget == market.insurance else 34
    require market.vault <= 10000000000000000 else 34
    require market.positive == market.ceiling else 34
    require market.positive * 1000000000000 == market.ceiling_num else 34
    require market.source_claims == market.ceiling_num else 34
    require market.credit_reserved == 0 else 34
    require market.matured == 0 else 34
    require market.earnings == 0 else 34
