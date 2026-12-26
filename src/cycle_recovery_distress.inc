require market.mode == 0 else 17
require market.capacity == 1 else 34
require market.group == market.key else 26
require portfolio.magic == market.magic else 29
require portfolio.header == 131088 else 32
require portfolio.group == market.key else 26
require portfolio.identity == portfolio.key else 26
require portfolio.version == 1114113 else 26
require portfolio.incarnation != 0 else 26
require market.stress == 0 else 17
require market.stale == 0 else 17
require market.stale_slots == 0 else 17
require market.budget == market.insurance else 34
require market.good_slot == market.current else 46
require is_zero(market, 1056, 2) == 1 else 17
view wrapper = market.settings[0] as Wrapper
    require wrapper.oracle_mode == 3 else 34
    require wrapper.liquidator_share == 0 else 34
    require wrapper.mark == wrapper.target else 34
    let mark:u64 = wrapper.mark
endview
require mark > 0 else 34
require mark <= 100000000 else 34
require portfolio.reserved == 0 else 34
require is_zero(portfolio, 212, 128) == 1 else 34
require portfolio.crystallized > 0 else 34
require market.backing == portfolio.crystallized * 1000000000000 else 34
require is_zero(market, 797, 96) == 1 else 34
require market.credit_reserved == 0 else 34
require market.vault == market.insurance + market.total + portfolio.crystallized else 34
require portfolio.valid == 1 else 46
require portfolio.bitmap == 1 else 34
require portfolio.certified_bitmap == portfolio.bitmap else 46
require portfolio.flags == 0 else 34
require load64(portfolio, 9012) == load64(market, 1021) else 46
require load64(portfolio, 9020) == load64(market, 1029) else 46
let epoch:u64 = load64(market, 981)
require load64(portfolio, 9028) == epoch else 46
require load64(portfolio, 9036) == load64(market, 989) else 46
view config = market.config[0] as Engine
    require config.funding == 0 else 34
    require config.mm_bps > 0 else 34
    require config.mm_floor <= 1000000000 else 34
    require config.liquidation_min == 0 else 34
    let rate:u64 = config.liquidation_bps
    let cap:u128 = config.liquidation_cap
    let floor:u64 = u64(config.mm_floor)
    let mm_rate:u64 = config.mm_bps
    let im_rate:u64 = config.im_bps
    let im_floor:u128 = config.im_floor
    let chunk:u128 = config.atoms
    let lifetime:u64 = config.close_lifetime
endview
require portfolio.capital <= market.total else 34
require portfolio.capital <= 100000000000 else 34
require portfolio.equity == i128(portfolio.capital) + portfolio.pnl else 46
var debt:u128 = 0
if portfolio.pnl < 0
    require portfolio.capital == 0 else 34
    require market.locked == 1 else 34
    require market.losses == 1 else 34
    debt = u128(0 - portfolio.pnl)
    require portfolio.deficit == debt else 46
else
    require portfolio.pnl == 0 else 34
    require market.locked == 0 else 17
    require market.losses == 0 else 34
    if portfolio.maintenance > portfolio.capital
        require portfolio.deficit == portfolio.maintenance - portfolio.capital else 46
    else
        require portfolio.deficit == 0 else 46
    end
end
for i in 0..15
    view inactive = portfolio.legs[i + 1] as DistressLeg
        require inactive.active == 0 else 48
    endview
done
if portfolio.active == 1
    require is_zero(portfolio, 9113, 112) == 1 else 17
else
    require is_zero(portfolio, 9057, 256) == 1 else 34
    require is_zero(portfolio, 9313, 98) == 1 else 34
end
view mut tally = market.counts[0] as Tally
    require tally.blockers == 2 else 34
    require tally.materialized >= 2 else 34
    require is_zero(tally.stale_certificates..stale_accounts) == 1 else 46
    view mut leg = portfolio.legs[0] as DistressLeg
        require leg.active == 1 else 36
        require leg.asset_index == 0 else 36
        require leg.adl == 1000000000000000 else 36
        require is_zero(leg.pad) == 1 else 36
        require is_zero(leg.residual) == 1 else 36
        require is_zero(leg.tail) == 1 else 36
        require leg.weight > 0 else 36
        require leg.weight <= 1000000000 else 34
        let quantity:u64 = u64(leg.weight)
        let notional:u64 = quoted(quantity, mark)
        require portfolio.worst == u128(notional) else 46
        var mm:u64 = notional * mm_rate / 10000
        if mm < floor
            mm = floor
        end
        require portfolio.maintenance == u128(mm) else 46
        var im:u128 = u128(notional * im_rate / 10000)
        if im < im_floor
            im = im_floor
        end
        require portfolio.initial == im else 46
        view mut book = tail(market)[0] as DistressBook
            require book.oracle == 3 else 34
            require book.id == leg.market_id else 36
            require book.life == 2 else 36
            require book.raw == mark else 46
            require book.effective == mark else 46
            require book.funding_price == mark else 46
            require book.asset_slot == market.current else 46
            require book.a_long == u128(leg.adl) else 36
            require book.a_short == u128(leg.adl) else 36
            require book.k_long + book.k_short == 0 else 36
            require leg.k < 0 else 36
            # A single leg opened at zero K. Check principal and debt together.
            let movement:u128 = u128(0 - leg.k) * leg.weight
            let loss:u128 = (movement + 999999999999999999999) / 1000000000000000000000
            require portfolio.crystallized + debt == loss else 34
            require is_zero(book.f..final_b_short) == 1 else 36
            require is_zero(book.obligations) == 1 else 36
            require is_zero(book.residual..mode_short) == 1 else 36
            require book.count_long == 1 else 36
            require book.count_short == 1 else 36
            require book.oi_long == leg.weight else 36
            require book.oi_short == leg.weight else 36
            require book.weight_long == leg.weight else 36
            require book.weight_short == leg.weight else 36
            require book.budget_long + book.budget_short == market.budget else 34
            require is_zero(book.spent_long..spent_short) == 1 else 34
            if leg.side == 0
                require leg.quantity == i128(leg.weight) else 36
                require book.k_long == leg.k else 46
            else
                require leg.side == 1 else 36
                require leg.quantity == 0 - i128(leg.weight) else 36
                require book.k_short == leg.k else 46
            end
            if portfolio.active == 1
