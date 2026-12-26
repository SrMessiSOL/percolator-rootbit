    # Only unencumbered provider principal may remain on the other side.
    var other:u128 = credit.short_fresh
    var other_epoch:u64 = credit.short_epoch
    var other_expiry:u64 = credit.short_expiry
    var other_status:u8 = credit.short_state
    var other_rate:u128 = credit.short_rate
    var other_bound:u128 = credit.short_bound
    if side_domain == 1
        other = credit.long_fresh
        other_epoch = credit.long_epoch
        other_expiry = credit.long_expiry
        other_status = credit.long_state
        other_rate = credit.long_rate
        other_bound = credit.long_bound
    end
    require other_bound == 0 else 17
    require other_rate == scale else 34
    if other == 0
        require other_epoch == 0 else 34
        require other_expiry == 0 else 34
        require other_status == 0 else 34
    else
        require market.capacity == 1 else 17
        if flow == 0
            if claim == 0
                # With a rounded zero credit the crystallized atom must
                # back the peer's loss domain. Do not reclassify it as
                # an independent provider deposit after a domain swap.
                require old_loss == old_backing else 17
            end
        end
        require other_epoch == 1 else 34
        require other_expiry > now else 17
        require other_status == 1 else 34
    end
    let unrelated:u128 = other / scale
    require unrelated * scale == other else 34
    let previous_rate:u128 = support_rate(old_backing - unrelated, market.positive)
    let next_rate:u128 = support_rate(backed - unrelated, face)
    let domain_backed:u128 = backed_num - other
    var epoch:u64 = risk - other_epoch
    var expiry:u64 = credit.long_expiry
    var status:u8 = credit.long_state
    if side_domain == 0
        require credit.long_rate == previous_rate else 34
        require credit.long_epoch == epoch else 34
    else
        require credit.short_rate == previous_rate else 34
        require credit.short_epoch == epoch else 34
        expiry = credit.short_expiry
        status = credit.short_state
    end
    if old_backing > unrelated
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
        epoch = epoch + 1
        if side_domain == 0
            credit.long_bound = face_num
            credit.long_exact = face_num
            credit.long_fresh = domain_backed
            credit.long_rate = next_rate
            credit.long_epoch = epoch
            credit.long_backing = domain_backed
            credit.long_expiry = expiry
            credit.long_state = status
        else
            credit.short_bound = face_num
            credit.short_exact = face_num
            credit.short_fresh = domain_backed
            credit.short_rate = next_rate
            credit.short_epoch = epoch
            credit.short_backing = domain_backed
            credit.short_expiry = expiry
            credit.short_state = status
        end
    end
endview
