require user.balance >= qty else 18
if market.stale_slots != 0
    var now:u64 = clock_slot()
    if market.current > now
        now = market.current
    end
    if now >= market.good_slot
        require now - market.good_slot < market.stale_slots else 38
    end
end
