    profile.mark = price
    profile.last_mark = now
    profile.halflife = 0
    profile.target = price
    profile.good_slot = now
endview
if selected == 0
    if now > market.good_slot
        market.good_slot = now
    end
    view mut mirror = market.settings[0] as Wrapper
        mirror.oracle_mode = 3
        mirror.mark = price
        mirror.last_mark = now
        mirror.halflife = 0
        mirror.target = price
    endview
end
accept
