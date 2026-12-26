for counter_word in 0..33
    store64(market.totals, counter_word * 8, 0)
done
market.next_id = u64(assets) + 1
market.rates = 0
market.last_slot = now
market.current = now
for tail_word in 0..17
    store64(market.trailing, tail_word * 8, 0)
done
store64(market.trailing, 129, 0)
