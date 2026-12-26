require market.current == clock_slot() else 17
require a.fee_slot == market.current else 17
require b.fee_slot == market.current else 17
require a.incarnation != 0 else 34
require b.incarnation != 0 else 34
require a.incarnation != b.incarnation else 34
require market.total == a.capital + b.capital else 34
require market.total + market.insurance == market.vault else 34
require market.vault <= 10000000000000000 else 34
require market.budget == market.insurance else 34
# All configured instruments must be manual and have no funding or loss history.
var assigned:u128 = 0
var occupied:u64 = 0
for slot_index in 0..active_count limit 14
    view item = tail(market)[slot_index] as TradeSlot
        require is_zero(item.rules) == 1 else 34
        require item.id == slot_index + 1 else 34
        require item.retired == 0 else 34
        require item.life == 2 else 34
        require item.effective == item.raw else 34
        require item.effective == item.funding_price else 34
        require item.effective > 0 else 34
        require item.effective <= 1000000000000 else 34
        require item.asset_slot == market.current else 34
        require item.a_long == 1000000000000000 else 34
        require item.a_short == 1000000000000000 else 34
        require is_zero(item.accumulators) == 1 else 34
        require is_zero(item.spent) == 1 else 34
        assigned = assigned + item.budget_long + item.budget_short
        if item.count_long == 0
            require is_zero(item.oi_long..residual) == 1 else 34
        else
            require item.count_long == 1 else 34
            require item.count_short == 1 else 34
            require is_zero(item.obligations) == 1 else 34
            require is_zero(item.residual) == 1 else 34
            occupied = occupied + 1
        end
    endview
done
require assigned == market.budget else 34
