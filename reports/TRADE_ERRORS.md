# Pair-specific errors for repeated Trade accounts

## Expected behavior

A repeated Trade portfolio in the seventh instruction must return custom
9 after the six setup instructions and three token calls. A market reused
as the portfolio in InitPortfolio must continue to return custom 2.
Check the whole transaction, including fee, rollback, ordered inner calls
and signed wire. No repeated account should be accepted by this profile.

Inspect all ten distinct pairs separately. Map an error by named roles
only when the pinned Rust observations agree across physical capacities
and both directions of trading. Keep inconsistent pairs explicit, and
check that the selection cannot affect a different instruction. Preserve
the existing position image and its historical comparison unchanged.

## Result

The [opt-in replay](../tests/check_trade_errors.py) uses the same
position handlers and named role pairs in the decoder. A global alias
error of 9 would also change the InitPortfolio result. All eight
overrides below name at least one role unique to Trade in the linked
image. The replay checks this condition at build time.

| Repeated roles | Number of inputs | Rust result | Experimental result |
| --- | ---: | --- | --- |
| Portfolio B repeats A | 64 | Custom 9 | Custom 9 |
| Signer B repeats A | 64 | Custom 8 | Custom 8 |
| Market or portfolio repeats either signer | 384 | IncorrectProgramId | IncorrectProgramId |
| Portfolio repeats market, capacity 1 through 4 | 16 | InvalidAccountData | Custom 2 |
| Portfolio repeats market, capacity 5 through 32 | 112 | AccountBorrowFailed | Custom 2 |
| InitPortfolio repeats market | 32 | Custom 2 | Custom 2 |
| Distinct accounts in Trade | 64 | Success | Success |

Of 736 transactions, 608 match fully apart from compute consumption.
The remaining 128 roll back identically and have different error codes.
The affected market image grows past the portfolio size between
capacities four and five. A single constant mapping for those account
pairs would obscure the observed change in failure mode. Their original
rejections stay in place. These cases use the ordinary distinct wallet
and state accounts from the fixtures, with one repeated pair at a time.
Competing errors and different account types may have different priority.

The original position ELF hash remains
`86e825c827376dfd689518dc1a208bcb1401b69bc9e1d0804e906e9deee72fd0`.
The 747,096-byte experimental image hash is
`a7074532ccc7425e533afefb7e6a74558c8d086168bd5a2d129ad6249905352a`.
The historical joined strict replay still tests its original ELF.
The new replay checks separate Rust and experimental transcript digests
and fails on unexpected differences, including any change to a known
error. With the reviewed compiler in `ROOTBIT_HOME`, run the first
command offline or supply the pinned Rust ELF in the build directory.

~~~sh
python -I tests/check_trade_errors.py
python -I tests/check_trade_errors.py build --reference-only
python -I tests/check_trade_errors.py build
~~~
