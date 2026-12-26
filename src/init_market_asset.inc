slot_record.mark = initial_price
slot_record.last_mark = now
slot_record.halflife = 600
slot_record.target = initial_price
slot_record.good_slot = now
if entry < u64(assets)
    slot_record.market_id = entry + 1
    slot_record.lifecycle = 2
    slot_record.raw_price = initial_price
    slot_record.effective = initial_price
    slot_record.fund_price = initial_price
    slot_record.last_slot = now
    slot_record.adl_long = 1000000000000000
    slot_record.adl_short = 1000000000000000
    slot_record.long_rate = 1000000000000
    slot_record.short_rate = 1000000000000
    slot_record.long_id = entry + 1
    slot_record.short_id = entry + 1
end
