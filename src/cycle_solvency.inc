# Recover cash from the vault and require the exact scaled balance.
# The vault bound keeps this multiplication within u128.
require market.vault >= market.insurance + market.total else 34
require market.backing == (market.vault - market.insurance - market.total) * 1000000000000 else 34
