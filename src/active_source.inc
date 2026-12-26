let domain:u32 = u32(selected * 2 + u64(side_domain))
view mut source = portfolio.domains[0] as ActiveSource
    require is_zero(source.encumbered) == 1 else 34
    require source.bound == old_pnl * scale else 34
    if old_pnl == 0
        require source.index == 0 else 34
        require source.id == 0 else 34
    else
        require source.index == domain else 34
        require source.id == identity else 34
    end
    if gain > 0
        source.index = domain
        source.id = identity
        source.bound = claim * scale
    end
endview
