# A newly funded pair is uncertified. A flat pair after the last close stays certified.
if a.valid == 0
    require occupied == 0 else 34
    require b.valid == 0 else 34
    require a.equity == 0 else 34
    require b.equity == 0 else 34
else
    require a.valid == 1 else 34
    require b.valid == 1 else 34
    require a.equity == i128(a.capital) else 34
    require b.equity == i128(b.capital) else 34
end
