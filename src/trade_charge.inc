let fee:u128 = ceil_charge(notional, u128(fee_bps), 10000)
view risk = market.config[0] as Engine
    var initial_req:u128 = notional * u128(risk.im_bps) / 10000
    if initial_req < risk.im_floor
        initial_req = risk.im_floor
    end
    var maintenance_req:u128 = notional * u128(risk.mm_bps) / 10000
    if maintenance_req < risk.mm_floor
        maintenance_req = risk.mm_floor
    end
endview
require a.capital >= fee else 34
require b.capital >= fee else 34
a.capital = a.capital - fee
b.capital = b.capital - fee
let fees:u128 = fee * 2
market.total = market.total - fees
market.insurance = market.insurance + fees
market.budget = market.budget + fees
