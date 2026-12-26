# Runtime-sized InitMarket trial

## Expected behavior before implementation

Compile one tag-0 ELF. For every accepted market, validate a 1,190-byte
prefix followed by a whole number of 1,797-byte slots. Infer allocation
from account size. The instruction selects between one and fourteen active
assets and cannot exceed allocation. Clear the entire suffix before assigning
profiles to every allocated slot and engine state only to configured slots.
Retain the wrapper's initialization, authority, mint, price and fee checks.
For an error, require full rollback, unchanged signer and mint, and only
the expected fee deducted from the payer.

Use the same binary across capacities 1 through 32, including all five
larger-layout cases rejected by the historical static candidates. Run the
full historical scenarios at 1, 2, 5, 14, 17, 18, 24 and 32. Add truncated
prefix, zero slots, incomplete first and final slots, extra trailing bytes,
allocated versus configured capacity, and repeat initialization. Match
status, signed transaction, post-state, fee and absence of inner calls
against the pinned Rust ELF. Independently generate the full expected
market bytes on success. Keep CU outside functional equivalence.

The previous [static trial](INIT_MARKET.md) binds a fixed slot region per
build. This experiment uses `zero_tail(market)`, bounded raw word stores
into `tail(market)` and a mutable record view for each slot. The fixed
prefix is unchanged. No allocation, reallocation or heap access is needed.
Keep static handlers reproducible and keep this suite separate from previous
totals. A successful run over these samples cannot prove behavior at all
account sizes or budgets.

## Design and replay

The old compiler rejected the runtime view at its closing `endview`. With
support for checked account tails, [the dynamic entry](../src/init_market_dynamic_v16.root)
reads allocation at runtime and clears the suffix in one operation. The
loop bound of 5,834 is the number of whole slots that fit in a 10 MiB
account after the header. It is a storage bound, not an execution guarantee.
The inherited argument, config, counter and asset initialization fragments
are shared with the fixed handler. Its expanded source stayed identical.

Set ROOTBIT_HOME to the Rootbit checkout at
`c8f3fdcc3656252bb5942227a65395951b9791f9`.
See [the reference setup](INTEGRATION.md#prepare-the-reference-and-local-vm)
for the second invocation. No RPC or wallet is involved.

~~~sh
python -I tests/check_dynamic_market.py
python -I tests/check_dynamic_market.py build
python -I tests/check_dynamic_market.py build --strict
~~~

[The driver](../tests/check_dynamic_market.py) compiles once per invocation.
Offline mode checks the full successful market images against a Python
model and verifies a transcript digest captured by calling `check(original)`
on the Rust ELF alone. The transcript covers input coordinates, pre-state,
signed bytes, fee, status and serialized market after each transaction. The
runner independently checks unchanged auxiliary accounts, absence of CPI
and full rollback. The second command additionally runs both ELFs on every
case and requires the pinned reference digest. Both modes check the five
compound faults separately. Strict mode also fails on the two expected
error differences.

## Local observations

One 93,448-byte ELF (`df71a4b1c0e99246dc692e4110afb1f4c5ae19d421bd520858f168a7487c9b94`)
matched all 416 single-scenario observations, with 80 commits and 336
rollbacks. These include 371 historical-style checks, 32 single-asset
initializations and 13 invalid lengths. The sweep covers capacities
2, 3, 6, 15 and 18 that required separate binaries in the old larger-layout
controls. Length tests cover incomplete prefixes, no slots and partial
records surrounding capacities 1, 17, 18 and 32. Some inputs overlap.

Three of five additional compound rejections matched exactly. A 1,189-byte
market combined with a wrong mint owner or excessive trading fee returned
`Custom(5)` in Rootbit. Rust returned `Custom(10)` and `Custom(14)`,
respectively. The prefix length guard executes before those validations.
Both programs rolled back. **419 of 421 observations matched overall.**

The following costs are for market bytes prefilled with `0xAB` at slot
1,234, with up to 14 configured assets. The static and dynamic Rootbit
measurements use the same owner mapping and transaction inputs.

| Allocated | Configured | Rust CU | Static Rootbit CU | Dynamic Rootbit CU |
|---:|---:|---:|---:|---:|
| 1 | 1 | 4,781 | 10,451 | 5,525 |
| 2 | 2 | 5,265 | 16,098 | 6,822 |
| 5 | 5 | 6,714 | 33,019 | 10,722 |
| 14 | 14 | 11,063 | 83,762 | 22,424 |
| 17 | 14 | 11,171 | 98,703 | 24,201 |
| 18 | 14 | 11,208 | — | 24,793 |
| 24 | 14 | 11,425 | — | 28,346 |
| 32 | 14 | 11,714 | — | 33,084 |

At allocation 14 the dynamic port used 73.23% fewer CU than the static
one. Rust used fewer CU throughout this sample. The new binary is 7,696
bytes smaller than each 101,144-byte static ELF. This is an isolated
tag-0 result. The cost difference includes a change in how the suffix is
cleared. No separate speedup is attributed to the record view alone.
Arbitrary slot counts, extreme fee parameters and constrained budgets
remain outside this measurement.

## Combined dispatch

The second build links the new initializer with the eleven other routes
in the [opening experiment](JOINED.md). The combined image is 668,832
bytes with SHA256 `60e6af7cc003be1dbadc60acf1c05ec8dcfb2914410d4c9ce262e00faf3d72a3`.
Its predecessor measured 677,704 bytes. Static builds remain selectable.
Six application instructions in a 971-byte transaction initialize a market,
open two portfolios, fund both and top up insurance. LiteSVM matched Rust
for every allocation from 1 to 32 with min(allocation, 14) active assets,
including account bytes, three token calls, transaction bytes and fee.
Setup at 32 slots cost 121,619 CU here and 157,939 CU in the Rust reference.

Adding a seventh instruction makes the signed transaction 1,014 bytes.
The positive one-slot first fill committed at 106,463 CU and the negative
fill at 106,690 CU. The reference used 255,420 and 255,422 CU. Zero size
and insufficient margin rolled back both histories after three token calls.
All 31 larger configurations reached the trade instruction. The candidate
rejected each with custom 5 and rolled back. Rust committed them. The
first-fill layout still requires a single slot. Relaxing that check without
implementing multi-asset bookkeeping would lose the meaning of the test.

The one-slot comparison also reproduced 39/39 first-fill cases (18 commits),
15 permission denials, three unsupported valid second fills and the
duplicate-portfolio error difference. The Rust validator accepted 6 opening
states and 36 post-trade portfolios. Across the original nine selectors the
13 CSV files matched the earlier [manifest](JOINED.csv) byte for byte after
line-ending normalization. That is 5,442/5,450, including eight unresolved
compute-budget differences. The separate mixed-prefix replay matched 150
commits and 138 rollbacks, detected 750 altered states and passed 150 Rust
post-state validations. The scopes overlap and must not be summed.

Run the first command offline. For the rest use the original Rust ELF and
host validators described in [the opening experiment](JOINED.md).
The integrated replay returns a failure on the known budget differences.
Run the final command separately to verify the exact historical reports.

~~~sh
python -I tests/check_frozen.py --joined --dynamic-market
python -I tests/check_joined.py build --dynamic-market --validator build/validate_initialization
python -I tests/check_write_invariants.py build --candidate build/joined-dynamic.so --validator build/validate_post
python -I tests/check_v16_integrated.py build --joined --rust-transfers --dynamic-market
python -I -S tests/check_reports.py build/integrated-60e6af7cc003 --joined
~~~
