# V16 invariants at observable instruction boundaries

## Contract before implementation

An end-to-end match can hide a wrong intermediate write overwritten by a
later instruction. For each distinct nonempty prefix of the mixed workload,
execute a fresh signed transaction starting from the same upstream insured
snapshot. Compare reference and candidate messages, status, fees, inner
instructions and all five accounts. For each commit also reconstruct the
last instruction's effects from the previous successful prefix, independently
of either ELF. Require all bytes and metadata outside those effects to stay
unchanged. A failed prefix must restore the **initial** five accounts, even
after earlier instructions succeeded. The payer still pays its fee.

| Operation | Postcondition for these fixtures |
|---|---|
| Deposit and withdraw | Classic SPL balances move in opposite directions. The market vault tracks custody. Capital and aggregate principal change together, with any realized loss reflected in the loss fields. Portfolio domains are compacted and nonzero transfers invalidate the certificate. The insurance ledger stays unchanged. |
| Top up insurance | Tokens move to custody. Market vault, insurance and budget increase by the amount. The long side receives the floor of half, the short side the remainder. Update a deposits-only allowance when applicable. Leave the portfolio unchanged. Only the six-account form synchronizes the ledger and increases its principal and deposits. |
| Sync insurance | Only the ledger may change. Its observation is the smaller of insurance and the sum of unspent side budgets. Reconcile profit or loss against a prior observation, or initialize the header, identity, counters and tail. |
| Policy changes | Only the specified configuration field or pair of fields in the market may change. |

This targets existing Rootbit programs and their typed account writes. No new
syntax or compiler behavior is needed. Prefix replay observes committed
instruction boundaries in separate transactions. It cannot inspect individual
sBPF stores, detect changes undone within a single instruction, or guarantee
the same CU budget as a longer transaction. These are fixture checks, not an
inductive proof over arbitrary states. Keep this suite separate from the
historical comparison totals.

## Checks and reproduction

[The runner](../tests/check_write_invariants.py) reuses the independent byte
models from the transfer, insurance, ledger and policy tests. It compares
each complete result with the pinned upstream implementation. It also flips
one bit in a selected byte of each account **after** every successful
transaction and requires the byte models to reject each altered result.
This covers both modified and untouched accounts. The separate Rust host
check calls the upstream portfolio and market predicates on the actual
candidate bytes and requires those predicates to leave the inputs intact.
Only the byte models and differential check cover SPL and ledger images.

Follow [the original setup](INTEGRATION.md#prepare-the-reference-and-local-vm)
and [rebuild the host validator](HISTORIES.md#reproduce) from this revision.
The default validator mode still checks transfer-only histories. Append
`.exe` to executable filenames on Windows.

~~~sh
python -I tests/check_write_invariants.py build --validator build/validate_post
python -I tests/check_histories.py build --validator build/validate_post
~~~

For a separate trial pass `--candidate PATH` to the first command instead of
recompiling. Compare the printed digest with the intended artifact. Without
`--validator`, the first command explicitly skips the host predicates.

## Local evidence

With the integrated ELF `fe241167255b`, the pinned reference `8c1d180ec7a0`,
Python 3.13, solders 0.29.0 and host rustc 1.95.0, all 288 prefixes matched
across capacities 1, 2 and 5. Each of the ten account forms had 15 commits,
including both top-up forms. All 150 committed market and portfolio pairs
passed the host predicates. All 138 rejected prefixes restored the initial
accounts. All 750 altered outputs were detected. The existing transfer-only
run still passed 1,200 transitions with 328 nonzero host validations.

The 288 prefixes include the 180 original mixed transactions and 108
additional shorter prefixes. Prefixes share starting states and operations.
This workload uses funded, insured accounts with ordinary classic SPL
balances. It does not exercise every loss, delegation or compaction path.
It cannot resolve differences on malformed inputs or at the CU limit.
