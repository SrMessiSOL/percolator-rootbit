view mut claim = portfolio.domains[0] as Claim
    require is_zero(claim.liens) == 1 else 34
    if profit > 0
        require profit == market.positive else 34
        require loss == 0 else 34
        require claim.id == market_id else 34
        require u64(claim.domain) == domain else 34
        require claim.face == face else 34
        if remaining == 0
            require portfolio.capital == market.total else 34
            consume = face
            amount = amount + profit
            claim.domain = 0
            claim.id = 0
            claim.face = 0
        else
            amount = 0
        end
    else
        require is_zero(claim.domain..face) == 1 else 34
        if portfolio.capital > 0
            require market.positive > 0 else 34
            require loss >= market.positive else 34
            require loss <= market.positive + 1 else 34
        end
    end
endview
for j in 0..31
    require is_zero(portfolio, 2856 + j * 196, 196) == 1 else 34
done
