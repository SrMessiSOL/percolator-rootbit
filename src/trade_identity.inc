require market.locked == 0 else 17
require market.stress == 0 else 17
require market.stale == 0 else 17
require is_zero(market, 981, 16) == 1 else 34
require is_zero(market, 1021, 16) == 1 else 34
require a.magic == market.magic else 29
require b.magic == market.magic else 29
require a.header == 131088 else 32
require b.header == 131088 else 32
require a.version == 1114113 else 26
require b.version == 1114113 else 26
require a.group == market.key else 26
require b.group == market.key else 26
require a.identity == a.key else 26
require b.identity == b.key else 26
require a.authority == signer_a.key else 25
require b.authority == signer_b.key else 25
require a.wallet == signer_a.key else 26
require b.wallet == signer_b.key else 26
