# Signed compute-limit probes for the eight transfer differences

## Contract before implementation

Keep the original signed deposit and withdrawal observations frozen. A
commit and a rollback on the same transaction must stay different. In
the four cases with room above the original limit, find each program's
lowest observed successful **explicit** limit by bisection and test the
same transaction on both programs one CU below, at and above each
boundary. Preserve the account snapshot, application instruction,
signers, fee and ordered SPL effects on every successful run. Recheck
rollback independently on every failure, including failures that have
already recorded a token call. Never infer the cause of a generic abort.

At the ceiling, retain the blocked verdict if Rust still rolls back.
Do not recommend a transaction above the local runtime limit. The
existing ticket experiment tests adjacent limits for a separate program.
The historical transfer preflight tests proposed budgets with headroom.
Neither supplies the adjacent transfer observations for these two ELFs.
This is an offline comparison harness. It requires no compiler change,
budget padding, transaction submission or edit to the historical corpus.

## Results

The paired control uses the same matched position image as the
[historical preflight](CU_EQUIVALENCE.md). Four of its failures occurred
under the default 200,000 CU limit. The table gives the first observed
success on the explicit-limit path for each program, in CU.

| Span | Instruction | Rust | Rootbit | Difference |
|---|---|---:|---:|---:|
| 109 | Deposit | 229,727 | 138,991 | 90,736 |
| 109 | Withdraw | 230,353 | 139,522 | 90,831 |
| 139 | Deposit | 285,913 | 176,931 | 108,982 |
| 139 | Withdraw | 286,539 | 177,462 | 109,077 |

All four original messages still differ. Explicit limits change the
signed message. At each observed minimum, success used the entire
limit. One CU higher gave identical account and token effects. One CU
lower yielded ProgramFailedToComplete with the same SPL call recorded
in the inner instruction trace. All account writes and token transfers
rolled back, except the payer's fee. A trace entry alone cannot establish
that the recipient was credited.

Spans 949 and 1179 still produced four one-sided failures at 1,400,000
CU. No higher limit was attempted. The original two explicit exhaustion
errors and six ambiguous full-meter aborts remain classified separately.
There were 169 paired observations across the eight inputs, counting
each distinct combination of state, operation and limit once. The extra
161 comparisons stay outside the original 110-case denominator.

## Method and limits

The [test](../tests/check_cu_bounds.py) measures both sides at each
integer midpoint and checks adjacent limits on both programs. Repeated
limits on the same snapshot reuse the same observations. Bisection
assumes a single monotone success interval under an explicit limit.
Every sampled outcome must satisfy that assumption. Untested limits
could behave differently, especially for programs inspecting the
remaining budget or the instruction list. These boundaries apply only
to the pinned runtime, inputs and images. The historical preflight's
proposed budgets retain their safety margin.

The [record](../tests/cu_bounds.json) stores the ordered probes for each
case. Each row contains the explicit limit or null for the implicit
default, Rust CU consumed, exact error, serialized inner calls and
the Rust observation digest. The offline replay reconstructs the Rust
receipt from its saved error and CPI list, the independent account
model and the new run's signed bytes and fee. It accepts the receipt
only after checking the full digest. The original rows must also match
the unmodified historical fixture. Live mode re-executes the pinned Rust
ELF. Both modes verify the signatures, decode the limit, compare exact
bytes within pairs and resolve account keys when comparing across
different limits.

With ROOTBIT_HOME set to the tested checkout, run the first command
offline. The second verifies both live ELFs. The final command prints
a fresh record for review without overwriting any fixture.

~~~sh
python -I tests/check_cu_bounds.py
python -I tests/check_cu_bounds.py build
python -I tests/check_cu_bounds.py build --capture
~~~
