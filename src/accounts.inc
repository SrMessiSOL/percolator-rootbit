input tag:u8 amount:u128
account owner signer
account market mut owned prefix ...MarketHeader
account portfolio mut owned grow magic:u64 header:u64 group:pubkey identity:pubkey wallet:pubkey version:u32 authority:pubkey capital:u128 pnl:i128 reserved:u128 settled:u128 spent:u128 counters:opaque80 credits:i128 history:opaque24 active:u64 legs:opaque2304 domains:opaque6272 certificate:opaque120 valid:u8 flags:opaque4 closing:u8 finalized:u8 canceled:u8 close_id:u64 asset:u32 market_id:u64 side:u8 gross:u128 reference:u64 deadline:u64 support:u128 burned:u128 insurance:u128 booked:u128 assigned:u128 adl:u128 drift:u128 residual:u128 prior:u128 released:u128 claim:u128 paid:u128 present:u8 complete:u8 tail:opaque112
account user mut ...SplAccount
account custody mut ...SplAccount
