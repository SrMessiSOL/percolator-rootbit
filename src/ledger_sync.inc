require market.long_spent <= market.long_limit else 34
require market.short_spent <= market.short_limit else 34
let available_long:u128 = market.long_limit - market.long_spent
let available_short:u128 = market.short_limit - market.short_spent
require available_long <= 340282366920938463463374607431768211455 - available_short else 37
var observed:u128 = available_long + available_short
if observed > market.insurance
    observed = market.insurance
end
if ledger.magic == 5784119745589622272
    require ledger.header % 65536 == 16 else 31
    require ledger.header / 65536 % 256 == 4 else 32
    require is_zero(ledger, 16, 32) == 0 else 33
    require is_zero(ledger, 48, 32) == 0 else 33
    require ledger.group == market.key else 25
    require ledger.recipient == owner.key else 25
    if observed >= ledger.observed
        let gain:u128 = observed - ledger.observed
        require ledger.profit <= 340282366920938463463374607431768211455 - gain else 37
        ledger.profit = ledger.profit + gain
    else
        let draw:u128 = ledger.observed - observed
        require ledger.loss <= 340282366920938463463374607431768211455 - draw else 37
        ledger.loss = ledger.loss + draw
    end
else
    zero_tail(ledger)
    ledger.magic = 5784119745589622272
    ledger.header = 262160
    ledger.group = market.key
    ledger.recipient = owner.key
    ledger.principal = 0
    ledger.deposited = 0
    ledger.withdrawn = 0
    ledger.profit = 0
    ledger.loss = 0
end
ledger.observed = observed
