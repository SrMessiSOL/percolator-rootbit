account market mut owned prefix ...MarketHeader
account a mut owned prefix ...PairAccount
account b mut owned prefix ...PairAccount
require tag == 6 else 24
require reported > 0 else 42
require reported <= 1000000000000 else 42
