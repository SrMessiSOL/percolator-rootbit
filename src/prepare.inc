if market.stale_slots != 0
    var now:u64 = clock_slot()
    if market.current > now
        now = market.current
    end
    if now >= market.good_slot
        require now - market.good_slot < market.stale_slots else 38
    end
end
require portfolio.magic == 5784119745589622272 else 29
require portfolio.header % 65536 == 16 else 31
require portfolio.header / 65536 % 256 == 2 else 32
require portfolio.version == 1114113 else 26
require portfolio.identity == portfolio.key else 26
require portfolio.authority == owner.key else 25
var packed:u64 = 0
for read_slot in 0..32
    let origin:u64 = 2660 + read_slot * 196
    if is_zero(portfolio, origin + 12, 184) == 0
        if packed != read_slot
            let final_word:u64 = load64(portfolio, origin + 188)
            for part in 0..24
                store64(portfolio.domains, packed * 196 + part * 8, load64(portfolio, origin + part * 8))
                store64(portfolio.domains, read_slot * 196 + part * 8, 0)
            done
            store64(portfolio.domains, packed * 196 + 188, final_word)
            store64(portfolio.domains, read_slot * 196 + 188, 0)
        end
        packed = packed + 1
    else
        if load64(portfolio, origin) != 0
            store64(portfolio.domains, read_slot * 196, 0)
        end
        if load64(portfolio, origin + 4) != 0
            store64(portfolio.domains, read_slot * 196 + 4, 0)
        end
    end
done
