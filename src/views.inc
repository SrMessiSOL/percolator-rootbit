var claims:u128 = 0
for domain_slot in 0..packed limit 32
    view domain_entry = portfolio.domains[domain_slot] as Domain
        let domain:u64 = u64(domain_entry.number)
        let source_id:u64 = domain_entry.source_id
        require domain < load32(market, 498) * 2 else 35
        let asset_base:u64 = 1702 + domain / 2 * 1797
        # The engine decodes every referenced asset, including both modes.
        require load8(market, asset_base + 16) <= 5 else 34
        require load8(market, asset_base + 497) <= 2 else 34
        require load8(market, asset_base + 498) <= 2 else 34
        for scalar in 0..8
            require load128(market, asset_base + 81 + scalar * 16) != 170141183460469231731687303715884105728 else 37
        done
        require source_id == load64(market, asset_base) else 35
        for prev in 0..domain_slot limit 32
            view prior_domain = portfolio.domains[prev] as Domain
                require prior_domain.number != domain_entry.number else 35
            endview
        done
        let bound:u128 = domain_entry.bound
        let credit:u64 = asset_base + 579 + domain % 2 * 184
        let ceiling:u128 = load128(market, credit)
        let fresh_backing:u128 = load128(market, credit + 32)
        let in_use:u128 = load128(market, credit + 80)
        let insured_total:u128 = load128(market, credit + 112)
        let insured_live:u128 = load128(market, credit + 128)
        let insured_prior:u128 = load128(market, credit + 144)
        require insured_total % 1000000000000 == 0 else 34
        require insured_live % 1000000000000 == 0 else 34
        require insured_prior % 1000000000000 == 0 else 34
        let encumbered:u128 = insured_live + insured_prior
        let rate:u128 = load128(market, credit + 160)
        require in_use <= fresh_backing else 34
        require encumbered <= insured_total else 34
        require load128(market, credit + 16) <= ceiling else 34
        require load128(market, credit + 48) >= load128(market, credit + 64) else 34
        let available:u128 = (fresh_backing - in_use) + (insured_total - encumbered)
        if available >= ceiling
            require rate == 1000000000000 else 34
        else
            require rate == mul_div_floor(available, 1000000000000, ceiling) else 34
        end
        require bound <= ceiling else 36
        let locked:u128 = domain_entry.locked
        require locked == domain_entry.counterparty + domain_entry.insurance else 36
        let impaired:u128 = domain_entry.impaired
        require locked + impaired <= bound else 36
        let effective:u128 = domain_entry.effective
        let backed:u128 = domain_entry.backed
        let insured:u128 = domain_entry.insured
        require backed + insured == effective * 1000000000000 else 36
        if effective > 0
            require (effective - 1) * 1000000000000 < locked else 36
        end
        require backed % 1000000000000 == 0 else 36
        require insured % 1000000000000 == 0 else 36
        if impaired == 0
            require domain_entry.impaired_effective == 0 else 36
        end
        let fee_slot:u64 = domain_entry.fee_slot
        require fee_slot <= market.current else 36
        if backed == 0
            require fee_slot == 0 else 36
        end
        claims = claims + bound
    endview
done
if claims != 0
    if portfolio.pnl > 0
        require claims >= u128(portfolio.pnl) * 1000000000000 else 36
    end
end
require portfolio.present <= 1 else 36
require portfolio.complete <= 1 else 36
if portfolio.present == 0
    require portfolio.prior == 0 else 36
    require portfolio.released == 0 else 36
    require portfolio.claim == 0 else 36
    require portfolio.paid == 0 else 36
    require portfolio.complete == 0 else 36
else
    require portfolio.claim <= 340282366920938463463374607 else 37
    require portfolio.claim * 1000000000000 <= portfolio.prior else 36
    require portfolio.paid <= portfolio.claim else 36
    if portfolio.paid == portfolio.claim
        require portfolio.complete == 1 else 36
    else
        require portfolio.complete == 0 else 36
    end
end
var bits:u64 = portfolio.active
let cap:u64 = load16(market, 496)
for i in 0..16
    view position = portfolio.legs[i] as Leg
        let leg:u64 = u64(position.active)
        require leg <= 1 else 34
        if leg != 0
            let asset_index:u64 = u64(position.asset_index)
            let side_id:u64 = u64(position.side)
            require side_id <= 1 else 34
            require position.b_stale <= 1 else 34
            require position.stale <= 1 else 34
            require position.k_snap_bits != 170141183460469231731687303715884105728 else 37
            require position.f_snap_bits != 170141183460469231731687303715884105728 else 37
            let adl_factor:u64 = position.adl
            require position.adl_high == 0 else 36
            require adl_factor >= 100000000000000 else 36
            require adl_factor <= 1000000000000000 else 36
            let weight:u128 = position.weight
            require weight > 0 else 36
            require weight <= 1000000000000000000000 else 36
            let remainder:u128 = position.remainder
            require remainder < 1000000000000000000000 else 36
            let basis_low:u64 = position.basis_low
            let basis_high:u64 = position.basis_high
            var magnitude:u64 = basis_low
            if basis_high != 0
                require basis_high == 18446744073709551615 else 36
                require basis_low != 0 else 36
                magnitude = 18446744073709551615 - basis_low + 1
            end
            require magnitude <= 100000000000000 else 36
            require weight * u128(adl_factor) >= u128(magnitude) * 1000000000000000 else 36
            let snap:u64 = position.epoch
            require snap == position.b_epoch else 36
            require i < cap else 35
            require asset_index < load32(market, 498) else 35
            let slot:u64 = 1702 + asset_index * 1797
            let life:u64 = load8(market, slot + 16)
            require life <= 5 else 34
            require load8(market, slot + 497) <= 2 else 34
            require load8(market, slot + 498) <= 2 else 34
            for bound_word in 0..8
                require load128(market, slot + 81 + bound_word * 16) != 170141183460469231731687303715884105728 else 37
            done
            require position.market_id == load64(market, slot) else 35
            if life != 2
                if life != 3
                    require life == 5 else 35
                end
            end
            let epoch:u64 = load64(market, slot + 481 + side_id * 8)
            if epoch != snap
                require load8(market, slot + 497 + side_id) == 2 else 35
                require snap < epoch else 35
                require epoch - snap == 1 else 35
            end
            if portfolio.closing == 1
                if asset_index == u64(portfolio.asset)
                    require portfolio.side != position.side else 36
                    require portfolio.adl == 0 else 36
                end
            end
            for prior in 0..i limit 16
                view preceding = portfolio.legs[prior] as Leg
                    if preceding.active != 0
                        require preceding.asset_index != position.asset_index else 35
                    end
                endview
            done
        else
            if is_zero(position.active..basis_high) == 0
                require position.side <= 1 else 34
                require leg != 0 else 35
            end
            require position.adl == 1000000000000000 else 35
            if is_zero(position.adl_high..stale) == 0
                require position.b_stale <= 1 else 34
                require position.stale <= 1 else 34
                require leg != 0 else 35
            end
        end
        require leg == bits % 2 else 35
        bits = bits / 2
    endview
done
require bits == 0 else 35
