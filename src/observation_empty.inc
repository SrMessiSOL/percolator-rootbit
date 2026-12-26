    require item.life == 2 else 17
    require item.id == index + 1 else 34
    require item.oi_long == 0 else 17
    require item.oi_short == 0 else 17
    require item.count_long == 0 else 17
    require item.count_short == 0 else 17
    require item.weight_long == 0 else 17
    require item.weight_short == 0 else 17
    require is_zero(item.obligations) == 1 else 17
    require item.a_long == 1000000000000000 else 34
    require item.a_short == 1000000000000000 else 34
    require item.effective == item.funding_price else 34
    require item.effective > 0 else 34
    require item.effective <= 1000000000000 else 34
    require now >= item.asset_slot else 35
