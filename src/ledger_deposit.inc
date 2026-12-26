if amount != 0
    let long_amount:u128 = amount / 2
    let short_amount:u128 = amount - long_amount
    require market.long_spent <= market.long_limit else 34
    require market.short_spent <= market.short_limit else 34
    require market.budget <= market.insurance else 17
    market.long_limit = market.long_limit + long_amount
    market.short_limit = market.short_limit + short_amount
    market.vault = market.vault + amount
    market.insurance = market.insurance + amount
    market.budget = market.budget + amount
    view mut allowance = market.settings[0] as Wrapper
        if allowance.deposits_only == 1
            allowance.remaining = allowance.remaining + amount
        end
    endview
end
require market.vault <= 10000000000000000 else 34
