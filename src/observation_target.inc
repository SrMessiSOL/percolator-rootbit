require portfolio.magic == market.magic else 29
require portfolio.header == 131088 else 32
require portfolio.version == 1114113 else 26
require portfolio.group == market.key else 26
require portfolio.identity == portfolio.key else 26
require portfolio.incarnation != 0 else 26
var revision:u64 = load64(market, 1021)
