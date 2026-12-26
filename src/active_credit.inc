# Only one source domain can hold claims and backing. No reservations or liens.
view config = market.config[0] as Engine
    let instruments:u64 = u64(config.slots)
    var horizon:u64 = segment_limit
    if config.max_h > horizon
        horizon = config.max_h
    end
    if config.close_lifetime > horizon
        horizon = config.close_lifetime
    end
    let mm_bps:u64 = config.mm_bps
    let im_bps:u64 = config.im_bps
    let mm_min:u128 = config.mm_floor
    let im_min:u128 = config.im_floor
endview
# Deposited insurance can remain on instrument zero while another slot
# holds the fees from this pair. No active instrument may hide spending.
var budgets:u128 = 0
for index in 0..instruments limit 14
    view allocated = tail(market)[index] as ActiveCredit
        require is_zero(allocated.spent) == 1 else 34
        budgets = budgets + allocated.long_budget + allocated.short_budget
    endview
    if index != selected
        view inactive = tail(market)[index] as TradeSlot
            require is_zero(inactive.oi_long..weight_short) == 1 else 34
        endview
    end
done
require budgets == market.budget else 34
let face:u128 = market.positive + gain
let backed:u128 = old_backing + debit
let face_num:u128 = face * scale
let backed_num:u128 = backed * scale
let previous_rate:u128 = support_rate(old_backing, market.positive)
let next_rate:u128 = support_rate(backed, face)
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
    var expiry:u64 = credit.long_expiry
    var status:u8 = credit.long_state
    if side_domain == 0
        require credit.short_bound == 0 else 17
        require credit.short_fresh == 0 else 17
        require credit.short_rate == scale else 34
        require credit.short_epoch == 0 else 34
        require credit.short_expiry == 0 else 34
        require credit.short_state == 0 else 34
        require credit.long_rate == previous_rate else 34
        require credit.long_epoch == risk else 34
    else
        require credit.long_bound == 0 else 17
        require credit.long_fresh == 0 else 17
        require credit.long_rate == scale else 34
        require credit.long_epoch == 0 else 34
        require credit.long_expiry == 0 else 34
        require credit.long_state == 0 else 34
        require credit.short_rate == previous_rate else 34
        require credit.short_epoch == risk else 34
        expiry = credit.short_expiry
        status = credit.short_state
    end
    if old_backing > 0
        require expiry > now else 17
        require status == 1 else 34
    else
        require expiry == 0 else 34
        require status == 0 else 34
        if debit > 0
            expiry = now + horizon
            status = 1
        end
    end
    if flow != 0
        risk = risk + 1
        if side_domain == 0
            credit.long_bound = face_num
            credit.long_exact = face_num
            credit.long_fresh = backed_num
            credit.long_rate = next_rate
            credit.long_epoch = risk
            credit.long_backing = backed_num
            credit.long_expiry = expiry
            credit.long_state = status
        else
            credit.short_bound = face_num
            credit.short_exact = face_num
            credit.short_fresh = backed_num
            credit.short_rate = next_rate
            credit.short_epoch = risk
            credit.short_backing = backed_num
            credit.short_expiry = expiry
            credit.short_state = status
        end
    end
endview
portfolio.capital = portfolio.capital - debit
market.total = market.total - debit
market.positive = face
market.ceiling = face
market.ceiling_num = face_num
market.source_claims = face_num
market.backing = backed_num
require market.vault == market.insurance + market.total + backed else 34
store64(market.epochs, 0, risk)
