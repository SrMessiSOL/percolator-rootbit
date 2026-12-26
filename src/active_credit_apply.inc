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
