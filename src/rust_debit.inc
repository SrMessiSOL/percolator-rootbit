# v16.rs 14960–14972. Both counter checks follow the equity check.
require market.total >= amount else 30
require market.vault >= amount else 30
