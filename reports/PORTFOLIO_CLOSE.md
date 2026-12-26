# Owner-authorized portfolio close

Tag 8 should return all lamports to the market, decrement the number of
materialized portfolios once, remove the empty data account and leave every
other account unchanged except for transaction fees. An unsigned, unauthorized,
funded or active close must roll back. A later instruction failure must undo
the transfer, account resize and counter change together.

Use the existing checked market, portfolio and tally layouts. The final
statement binds the signer to the stored wallet before clearing the entire
dynamic account. This lane covers canonical empty portfolios initialized
through the public wrapper, including principal settlement. It excludes
terminal cleanup by a different market authority, canceled close progress,
other inert receipts and reallocating short inputs.

## Evidence

The [transcript](../tests/check_portfolio_close.py) compares 36 commits and
24 rollbacks at market capacities 1, 3, 14 and 32. It includes creation
and closure in one transaction, closing after both principal payments,
and a later invalid instruction after the two CPIs and two closures.
Independent checks reconstruct the market data with exactly one change
to the u64 count at byte 949, sum the old balances, check absence at both
removed keys and compare every unrelated account except the fee payer.
The receipt hashes encode a purged account as JSON null. They retain
the exact prior representation of every surviving account.

The standalone and linked verifiers require the source, beneficiary,
signer, stored key, 9,419-byte prefix and order of all four effects.
The application binds the market key and portfolio group before closure.
The compiler checks the stored signature and both owners, credits the
market, zeros the portfolio balance, clears the runtime data and stores
length zero. The runtime may purge the key at the end of the transaction.
This experiment does not give a general guarantee against later funding.
