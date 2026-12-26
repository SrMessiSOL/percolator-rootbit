record ClaimLeg active:u8 asset_index:u32 market_id:u64 side:u8 quantity:i128 adl:u64 pad:opaque8 k:i128 residual:opaque24 weight:u128 tail:opaque42
record ClaimBook oracle:u8 profile:opaque511 id:u64 retired:u64 life:u8 raw:u64 effective:u64 funding_price:u64 asset_slot:u64 a_long:u128 a_short:u128 k_long:i128 k_short:i128 accrual:opaque160 oi_long:u128 oi_short:u128 count_long:u64 count_short:u64 obligations:opaque32 weight_long:u128 weight_short:u128 residual:opaque114 budget_long:u128 budget_short:u128 spent:opaque48
record Claim domain:u32 id:u64 face:u128 liens:opaque168
record Credit bound:u128 exact:u128 fresh:u128 spent:u128 receivable:u128 liabilities:opaque80 rate:u128 epoch:u64
record Reserve id:u64 fresh:u128 liened:u128 consumed:u128 impaired:u128 earnings:u128 expiry:u64 status:u8
record Balance pnl:i128 reserved:u128 settled:u128 other:opaque128
input tag:u8 legacy_fee:u128
account owner
account market mut owned prefix ...MarketHeader book:opaque1091 credits:opaque368 reserves:opaque194 reservations:opaque144
account portfolio mut owned prefix ...PairAccount
account user mut ...SplAccount
account custody mut ...SplAccount
account authority
callee spl "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
pda authority = ["vault",market.key]
pda custody = [program_id("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"),custody.authority,spl.key,custody.mint]
require tag == 30 else 24
