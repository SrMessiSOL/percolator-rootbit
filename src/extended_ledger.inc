let recovery_code:u64 = load16(market, 1056)
if recovery_code != 0
    require recovery_code % 256 == 1 else 34
    require recovery_code / 256 <= 7 else 34
end
view payout_ledger = market.payout[0] as Payout
    require payout_ledger.halted <= 1 else 34
    require payout_ledger.finalized <= 1 else 34
endview
