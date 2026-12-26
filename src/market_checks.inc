require market.magic == 5784119745589622272 else 29
require market.header % 65536 == 16 else 31
require market.header / 65536 % 256 == 1 else 32
require data_len(market) >= 1190 else 33
require (data_len(market) - 1190) % 1797 == 0 else 33
