# Trading at configured marks in the integrated cycle

## Intended behavior

The existing position handler accepts manual books at one clock. V16
also permits authenticated profiles with a configured effective price.
In both cases an order's reported execution price must be in range.
Fees and risk must use the effective book price, even for orders with
an extreme reported price. Keep all price and funding state unchanged
through a trade. Retain the paired portfolios' owner, signer, quantity,
leg identity, exposure, budget, collateral and certificate constraints.

Use the checked tag-6 declaration and the same typed position views.
Verify each selected profile before computing exposure. Only accept
manual books or a fresh authenticated price already reflected in the
book. Reject pending mark changes, stale clocks and nonzero settlement
or funding history rather than trading through these states. Match the
base profile against the wrapper. Allow a third empty keeper portfolio
when the two supplied portfolios still account for all capital, active
legs and settlement blockers. Do not let an additional funded portfolio
or an unexplained blocker through.

Exercise manual and mixed profiles from initialization on one executable.
For both signs, compare resizing, partial reduction, close, sparse reuse
and reversal, with different prices on different active instruments.
Compare the exact output of Rust at each step and rebuild both accounts
and their margin contributions independently from the old leg contents.
An invalid later order must reverse all earlier effects in the transaction.
Retain the old manual image and check its hash after sharing position code.

## Decision and limits

The [original profile](../src/position_trade_v16.root) required a manual
base oracle, an all-zero rules field on every slot and exactly two materialized
portfolios. Merely removing those checks would admit unsupported profile
types and inconsistent prices. The [cycle variant](../src/cycle_trade_v16.root)
reads each price profile and then its trading fields at the same bounded
index. It checks mode 0 or 3, effective price, target, mark, stored clock
and the base wrapper. Both variants reuse the same paired-leg scan,
certificate reconciliation, matched quantity and risk calculations, fee
accounting and final writes. No specialized compiler optimization is needed.
The general linker lets tag 62 report stale time as custom 19 and tag 6
retain custom 17 for an invalid stored leg even though the sources use
the same local error number.

These operations require a matched pair, at most fourteen instruments,
one common clock slot, unchanged oracle and funding epochs, canonical
initialized profiles and zero existing counterparty backing. The optional
third account is absent from the order itself. Zero unaccounted capital
and no unaccounted blockers are necessary, but this order cannot inspect
that account. Valid initialization and prior account provenance remain
assumptions. A later-clock order can be valid in Rust while this restricted
handler rejects it. A new mark requiring accrual must be processed separately.
This handler does not reopen a position after settlement or liquidation.

## Evidence

The [replay](../tests/check_cycle_trade.py) runs from fresh addresses.
It compares signed bytes, all tracked account images, errors, SPL effects
and fees. The Rust control has 108 commits and 14 rollbacks. It includes
all thirteen [distress setups](DISTRESS.md) through the opening trade.
One transaction initializes the market, funds the pair, configures two
prices and trades both instruments. Adding an invalid final trade undoes
the token and position effects. The replay also reaches fourteen open
legs with mixed price sources and with fourteen authenticated marks.
Each single fill is compared with the [packed model](../tests/check_positions.py).
Ten local rejection controls for modified profiles, malformed state and
an extra funded portfolio remain outside the Rust transcript.

The six-tag test image at Rootbit `e55fcdd` is 522,520 bytes with SHA-256
`39368b2dca4a151a69ff05aa3440e102786b7413c92538e9d4b4dcd54ef64160`.
Its Rust transcript digest is
`a1decb6c13c1564a8d65121f082d02669db17eeb50d2dbcf9613c5ed263c0f4d`.
It also preserved 373 manual observations and 21 extended-account cases.
The unchanged historical twelve-tag image still hashes to
`86e825c827376dfd689518dc1a208bcb1401b69bc9e1d0804e906e9deee72fd0`.
Both compiler modes check 18 dynamic words in ten typed assignments
on the trade handler. The six-tag image has 57 dynamic sites, including
49 typed words. The larger integrated program has a separate inventory.

Set `ROOTBIT_HOME` to the reviewed compiler checkout. The first command
uses saved Rust digests. The other two require the pinned Rust ELF.

~~~sh
python -I tests/check_cycle_trade.py
python -I tests/check_cycle_trade.py build --reference-only
python -I tests/check_cycle_trade.py build
~~~
