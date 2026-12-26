# v16.rs 1299–1303. The principal settlement debit is min(capital, loss).
if portfolio.capital < loss
    require market.total >= portfolio.capital else 30
else
    require market.total >= loss else 30
end
