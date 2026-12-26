market.current = now
market.last_slot = now
store64(market.rates, 0, revision)
store64(portfolio.epochs, 0, revision)
store64(portfolio.epochs, 8, load64(market, 1029))
portfolio.equity = i128(portfolio.capital)
portfolio.valid = 1
accept
