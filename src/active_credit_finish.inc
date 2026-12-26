portfolio.capital = portfolio.capital - debit
market.total = market.total - debit
market.positive = face
market.ceiling = face
market.ceiling_num = face_num
market.source_claims = face_num
market.backing = backed_num
require market.vault == market.insurance + market.total + backed else 34
store64(market.epochs, 0, risk)
