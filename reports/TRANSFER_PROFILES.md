# Transfer policies in the v16 differential test

## Expected behavior

The default build must keep its account-key binding and aggregate-capital
guard, including their error order. The separate `--rust-transfers` build
must match the pinned Rust behavior for all 678 transfer controls, using the
same comparisons, account images, errors, CPI and rollback checks. The
profile is fixed at build time. No instruction or account selects it.

Both programs require the account owner, signer, portfolio key and token
checks in the wrapper. Zero Withdraw skips engine validation. Deposit,
including zero, and nonzero Withdraw validate the portfolio.

* Group identity in Rust is `require portfolio.group == market.group else 26`.
  The engine compares the two stored identifiers. The wrapper checks the
  portfolio account key separately. The guarded program additionally
  requires both stored group IDs to equal the market account key.
* Rust checks subtraction where the amount is known. Require enough
  aggregate capital to settle the smaller of a loss and individual capital
  before testing the remaining loss. For a withdrawal, check aggregate
  capital and vault funds after the equity check. Use `else 30` for
  counter underflow (wire error 25). The guarded program first requires
  individual capital to fit in aggregate capital.

See the [pinned revisions](../NOTICE.md), wrapper lines 5668–5787 and
10836–10849, engine lines 1293–1308, 4053–4073, 14274–14298, 14913–14980
and 15349–15384. The altered aggregate controls are synthetic. Neither
reachability nor impossibility follows from this comparison. Keep the
guarded default until that question has independent evidence.

## Implementation and replay

The [integration driver](../tests/check_v16_integrated.py) expands the
ordinary handlers first. The diagnostic profile exchanges the two account-key
conditions for [stored group equality](../src/rust_group.inc) and exchanges
the aggregate precondition for checks at [settlement](../src/rust_loss.inc)
and [debit](../src/rust_debit.inc). It requires each edited line to occur
exactly once. Any changed or duplicate anchor stops the build. This is local
source composition for two handlers in the comparison harness. Neither
the compiler nor the test oracle knows a new instruction. No test input
or outcome is available to the builder.

Using the [pinned setup](INTEGRATION.md#prepare-the-reference-and-local-vm)
and Python 3.13.9, run the following commands separately. The first exits
1 because it retains the nine differences. The second and third exit 0.

~~~sh
python -I tests/check_v16_integrated.py build --lane contract
python -I tests/check_v16_integrated.py build --lane contract --rust-transfers
python -I tests/check_transfer_profiles.py build
~~~

| Program | Bytes | ELF SHA256 | Transfer comparisons |
|---|---:|---|---:|
| Guarded | 447704 | `fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f` | 669/678 |
| Rust transfer rules | 448336 | `3b80266ad0a3376f8b2129023a701fbe52393a98983b934123889281d513a522` | 678/678 |

The 654 core rows agree in both builds. On the 24 aggregate controls,
the guarded program returns 16 instead of committing three paired-group
cases. It returns 13 instead of committing three high-capital and two
low-total cases, and 13 instead of 25 on the low-total withdrawal. The
diagnostic matches all 24. No row was reclassified. Its contract CSV LF
SHA256 is `6a5720d8e51c10c62223aa4334fbf78248204b3dda099fc4f9fce34f7c2be456`.

## Additional controls

[The boundary runner](../tests/check_transfer_profiles.py) compares three
hash-pinned ELFs. Its 28 synthetic controls at each of three capacities
exercise a shared nonzero ID, a high-byte mismatch, a distinct portfolio
key, capital around the total, and loss, aggregate and vault boundaries.
It compares the diagnostic observation to Rust, pins the expected error
for each program, reconstructs successful account bytes and requires
rollback with no CPI on these rejected inputs.

The diagnostic agrees on 84/84. The guarded program differs on 45/84,
including three additional underfunded vault counter cases where generic
checked subtraction returns 11 and Rust returns 25. Both reject. An early
trial changed the insurance amount without the associated reserve fields.
That trial also failed shape validation at solvent boundaries, so the final
vault cases start from the pre-insurance history. These controls deliberately
concentrate on disagreement. Keep them separate from the archived matrix.

Matching observations on these rows does not establish equivalence over
all states, error combinations, execution budgets or instructions. The
added 632 bytes also rule out treating this change as a free optimization.
