require data_len(feed) >= 248 else 33
require load64(feed, 0) == 8451428563605107552 else 43
require load8(feed, 8) != 0 else 43
require load8(feed, 138) == 6 else 43
require load32(feed, 143) != 0 else 43
require load32(feed, 148) == 1 else 43
require load64(feed, 200) != 0 else 43
let timestamp:u64 = load32(feed, 208)
require timestamp > 0 else 43
let seconds:i64 = clock_unix_timestamp()
require seconds >= i64(timestamp) else 38
let age:u64 = u64(seconds) - timestamp
require age <= max_age else 38
let answer:u128 = load128(feed, 216)
require answer > 0 else 43
require answer <= 1000000000000 else 43
let price:u64 = u64(answer)
