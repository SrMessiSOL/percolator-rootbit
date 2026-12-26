# V16 observable behavior before integration

Rootbit v4 is the product. Keep the compiler fixed at 6bfd0c2 for this
experiment. Use checked source, explicit account roles, ordinary guards and
named errors. No compiler path may know an instruction name or protocol ID.

1. Preserve the historical guarded binary and its strict test. In a second
   local build compare group identifiers as stored in the two records and
   check the debit against available aggregate principal at the operation
   that consumes it. Both builds must retain existing decoding, account,
   permission, arithmetic, transfer and rollback checks. Report any change
   in acceptance separately, including inconsistent synthetic inputs.
2. With the same signed message, snapshot and CU limit, require identical
   success or error (including instruction index), account images, ordered
   CPI data and fees. Never turn divergent commit decisions into a match.
   For a second, explicitly rebuilt message, allow a new limit only after
   both programs succeed at the ceiling and at the suggested limit with the
   same observable effects as the original success. Treat a generic VM abort
   as ambiguous even at the limit. No claim about its cause follows from
   consumed units alone. At the ceiling, record a block. No retries on chain,
   no artificial CU padding and no counting diagnostic budgets as valid.
3. Verify complete accounts against an independent model at observable
   instruction boundaries. A later failure must restore every earlier write,
   leaving only the payer fee. State snapshots do not expose internal stores.
4. Replay fixed reference observations in CI without a network RPC, user
   wallet or unpinned compiler. Make changes to expected behavior explicit.
   A passing regression check and strict parity are separate properties.
5. Test initialization and the first trade separately. Count an instruction
   only after its complete entry is integrated, tested and differentially
   replayed. Keep all calls to the upstream program visible.
6. Check the same tag/arity and rollback behavior in an independent
   constant-product pool. Prefer existing language features. If a second
   program needs a new rule, specify and replay both before changing v4.

## Decision after replay

Use [the original guard profile](INTEGRATION.md) by default. The
[transfer profile](TRANSFER_PROFILES.md) agrees with all the recorded
Rust transfer observations. It accepts malformed synthetic combinations
rejected by the guarded build. Neither public reachability nor impossibility
was established for those combinations. Adopt no weaker production policy
from this result. The compiler cannot make that protocol decision.

| ELF | Size | Original strict corpus | Remaining differences |
|---|---:|---:|---|
| Guarded | 447,704 | 5,433 / 5,450 | 9 semantics, 8 budget |
| Rust transfer profile | 448,336 | 5,442 / 5,450 | 8 budget |
| Joined opening experiment | 677,704 | 5,442 / 5,450 | 8 budget |

The denominators reuse the same inputs. The original corpus exercises
nine selectors. The [joined opening experiment](JOINED.md) adds restricted
handlers for three more tags. Its separate probes revealed further
limitations. Keep the market layout, error ordering, repeated trades and
budget controls outside the historical denominator.

## Budget decision

See the [compute-limit policy](CU_EQUIVALENCE.md) for the executable
classification, the independent ticket control and the rebuilt receipts.

Strict comparison uses the original signed transaction. Require the same
commit, error and failing instruction index. Both rejections with different
effects or invocation histories remain differences. Logs and CU counts are
diagnostics. Do not excuse a mismatch on the basis of a cheaper execution.

For the eight single-instruction differences the paired preflight observed
the following results on the Rust-transfer and joined builds. Each pair
executes the same transaction within a fixed local snapshot.

| Span | Original CU limit | Deposit retry CU | Withdraw retry CU | Interpretation |
|---|---:|---:|---:|---|
| 109 | 200,000 | 252,700 | 253,389 | Same effects on rebuilt messages |
| 139 | 200,000 | 314,505 | 315,193 | Same effects on rebuilt messages |
| 949 | 1,400,000 | blocked | blocked | Synthetic setup at ceiling |
| 1179 | 1,400,000 | blocked | blocked | Synthetic setup at ceiling |

The encoded CU limit changes signed bytes and can change account indices.
Within each rebuilt pair require identical wire bytes, statuses, accounts,
inner instructions and fees. Across messages compare accounts, resolved
CPI keys and payloads, and fees to the original success. Only consider an
exact VM budget status or a full-meter generic abort for investigation.
A generic abort has no proven cause. Require a fresh success at the ceiling,
then retest the suggested limit with a 10% margin capped at the ceiling.
This yields a local simulation result, never permission to submit or
silently retry an operation. Four of the two-instruction controls diverged
even on failure. The preflight kept them separate.

## Reproduce and review

Prepare the pinned Rust ELF as described in [Integration](INTEGRATION.md).
The first pair of commands must exit 1 on the documented mismatches.
The remaining commands validate the experiment and must exit 0.

~~~sh
python -I tests/check_v16_integrated.py build
python -I tests/check_v16_integrated.py build --rust-transfers
python -I -S tests/check_reports.py build/integrated-fe241167255b
python -I -S tests/check_reports.py build/integrated-3b80266ad0a3 --rust-transfers
python -I tests/check_transfer_profiles.py build
python -I tests/fee_oracle/check_plans.py build build/integrated-3b80266ad0a3/percolator_rootbit.so 3b80266ad0a3376f8b2129023a701fbe52393a98983b934123889281d513a522
~~~

The [workflow](../.github/workflows/develop.yml) uses the frozen compiler
and runtime. It runs ten independent budget tests. It compiles both
images, executes 678 transfer and 110 budget controls per image and
checks the exact mismatch coordinates, acceptance or error and expected
account effects. It also replays 288 mixed prefixes per image with
independent state reconstruction and 750 negative controls. See
[post-write scope](WRITE_INVARIANTS.md). No signed user transactions,
live RPC or reference binary are needed in CI. Run locally with

~~~sh
python -I -S tests/test_budget.py
python -I tests/check_frozen.py
~~~

The recorded expected receipts came solely from the pinned Rust ELF.
The compressed inputs are synthetic LiteSVM accounts. The digests
include transaction bytes, status, account images, ordered inner calls
and fees. Mixed prefixes also include CPI depth. To regenerate into a
**new** directory for review, use the command below, then compare the
four rust-* fixtures. Nothing in CI updates them. Check digests and
differences against a fresh live replay before accepting new expectations.

~~~sh
python -I tests/check_frozen.py --capture build build/review-reference
~~~

For the [new compiler](JOINED.md), use the same two checks with
`--joined` added only to check_frozen.py. The local compiler suite
passed 347 tests and retained 53 binary fixtures. Its independent
constant-product swap adapter, growth journal and issuer registry
exercise account choice, suffix clearing and owner errors. The pool
adapter does not establish parity with the complete SPL protocol.

## Remaining work

1. Decide how to represent a checked mutable region sized at runtime
   and validate that design on a second variable-size program.
2. Test instruction-specific alias errors and short-account validation
   priority before changing the default dispatcher.
3. Specify position resizing and settlement before adding another
   trade. Preserve the existing first-fill, rollback and budget cases.
4. Continue checking postconditions at public boundaries. These results
   do not prove every machine store or all reachable histories.
