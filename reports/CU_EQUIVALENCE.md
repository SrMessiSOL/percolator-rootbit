# Equivalence at a compute limit

## Contract before replay

Use a fixed snapshot, runtime and signed transaction, including the effective
CU limit. Record two separate answers.

1. **Did the same transaction have the same observable outcome?** Require
   identical account images, success or exact error with instruction index,
   ordered inner calls and fees. Refuse to compare different wire bytes or
   fees. A commit against a rollback always fails, including when Rootbit
   costs less. Compare rejected transactions just as strictly. Require
   rollback against the pre-state except for payer fees in each VM adapter.
2. **What did the meter show?** Record the signed candidate minus reference
   CU delta and each side's full-meter evidence separately. Only the exact
   runtime error `ComputationalBudgetExceeded` at the limit confirms
   exhaustion in this experiment. `ProgramFailedToComplete` at that limit
   is ambiguous. A custom error, partial meter or success using exactly
   the limit gives no such evidence. Identical generic rejections can
   match as observations without establishing the cause of either one.

An offline diagnostic may rebuild a message after a one-sided full-meter
failure of either kind. Record the original verdict first. Require two
commits at the ceiling and retest the exact proposed limit with 10% margin,
capped at 1,400,000. Keep the same application instructions, snapshot and
signers. The signed message must change. Compare raw transactions within
each pair and preserve state, resolved CPI keys and data, order and fee
against the original commit across pairs. Block at the ceiling or on
failed rechecks. Never convert a simulation into an original match or
infer a generic abort's cause from the success of a different message.

The [comparator](../tests/budget_compat.py) relies on each local VM
adapter to construct the same application calls with the same signers,
provide the effective limit, restore the snapshot and check rollback.
It compares signed bytes within each pair and checks that distinct limits
produce distinct messages. It does not independently decode or authenticate
the signers. The [transfer adapter](../tests/transfer_vm.py) flattens
ordered inner calls, retaining keys and payloads. The [mixed-prefix
controls](../tests/check_frozen.py) separately compare call grouping and
stack depth.

## Language decision

Keep ordinary checked record writes, guards and error codes. This policy
belongs in the comparison harness. Adding protocol-dependent padding,
changing assertions or raising the original budget would change the test.
The prior preflight already checked pairs locally, but the frozen gate only
required a different digest and lower CU for the eight cases. It could not
by itself explain the failure or check a proposed message. Bind those
receipts to the recorded Rust digests, keep the original denominator and
check rebuilt messages separately.

Exercise the same rule on a nonfinancial ticket registry. On an exact-size
account, issuing a ticket with or without explicit suffix clearing must
produce identical ticket bytes and registry counter at ample budget. Sweep
the two execution thresholds including one CU below, at and above each.
Compare both directions. A failed issuance must leave both accounts intact.
This control makes no claim about tickets with extra bytes.

## Results

[Live comparisons](../tests/check_v16_integrated.py) on the matched-position
image `86e825c82737` retained **102 of 110** strict matches and reproduced
the original edge CSV byte for byte. Each row below covers one deposit and
one withdrawal. In all eight transactions only Rootbit committed.

| Span | Original CU | Reference failure | New-message simulation |
|---|---:|---|---|
| 109 | 200,000 | ComputationalBudgetExceeded, instruction 0 | Both commit at 252,700 and 253,389 CU respectively |
| 139 | 200,000 | ProgramFailedToComplete, instruction 0 | Both commit at 314,505 and 315,193 CU respectively |
| 949 | 1,400,000 | ProgramFailedToComplete, instruction 1 | Blocked at the ceiling |
| 1179 | 1,400,000 | ProgramFailedToComplete, instruction 1 | Blocked at the ceiling |

The [preflight](../tests/fee_oracle/check_plans.py) also compared 32
single-transfer and 32 double-transfer messages, reusing boundary inputs.
Each group had 24 strict matches. Four two-transfer messages failed on
both sides at different instructions and remained different. Results are
specific to the pinned Rust image and solders 0.29.0.

The [ticket registry](../tests/check_ticket_budget.py) needed 913 CU for
the exact-size path and 915 CU with explicit suffix clearing. Both rolled
back at 912, only one committed at 913 and 914, and both committed at 915
and 916. Swapping the sides preserved the verdict. The failures were
generic. A successful 1,007 CU simulation did not change those verdicts.

## Reproduction

Set `ROOTBIT_HOME` to Rootbit `80dc917`. The first three commands use
no Rust binary. The last three require the [reference build](INTEGRATION.md)
and the matching [position image](POSITIONS.md). The live edge comparison
must exit 1 and retain the eight differences.

~~~sh
python -I -S tests/test_budget.py
python -I tests/check_ticket_budget.py
python -I tests/check_frozen.py --joined --dynamic-market
python -I tests/check_v16_integrated.py build --positions --rust-transfers --lane edges
python -I tests/fee_oracle/check_plans.py build build/integrated-86e825c82737/percolator_rootbit.so 86e825c827376dfd689518dc1a208bcb1401b69bc9e1d0804e906e9deee72fd0
python -I tests/check_frozen.py --capture build build/new-reference
~~~

The capture command writes only to a new directory. With the pinned
reference the three historical fixture hashes were unchanged. Compare
all four files, including [four additional Rust receipts](../fixtures/rust-rebuilt.jsonl).
The regression reconstructs the reference rollback with the exact error,
empty CPI list, pre-state, fee and signed bytes. For a rebuilt success it
checks the candidate's full observation against the Rust digest at that
limit. The digest binds all compared fields except consumed units, recorded
separately. This verifies the sampled messages. It does not establish
equivalence for every possible budget or the cause of a generic abort.
