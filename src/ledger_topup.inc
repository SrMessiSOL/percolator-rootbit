require ledger.principal <= 340282366920938463463374607431768211455 - amount else 37
require ledger.deposited <= 340282366920938463463374607431768211455 - amount else 37
require ledger.observed <= 340282366920938463463374607431768211455 - amount else 37
ledger.principal = ledger.principal + amount
ledger.deposited = ledger.deposited + amount
ledger.observed = ledger.observed + amount
