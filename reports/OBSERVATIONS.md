# V16 observation contracts

A single signed message must determine the layout. Select by exact length
then account count. Never use a failed validation as a signal to fall
through. Keep the 10-byte zero-hint and 13-byte one-hint Crank on one
program ID. A 16-byte pair of distinct in-range manual or authenticated
observations should update both assets in one transaction. A bad second
observation must roll back the first. Limit the pair to a flat target
and two balanced empty books within one accrual interval.

For external input use a single Chainlink transmission in V16's native
format, with six decimals and no inversion or rescaling. Configure the
profile only under the current asset authority. Bind the configured key
to the actual feed, check the store owner, exact discriminator, round,
live length, slot, timestamp and positive answer. Check freshness against
the runtime Unix clock and ignore both time hints. Roll back an invalid
owner, key, future, stale or contradictory observation. A repeated quote
must not advance publication time. The base asset must update the wrapper
mirror. No CPI, sign-off by the keeper or host-provided price certificate
is needed.

Use ordinary checked records, the existing Clock and exact wire dispatch.
The old linker could only combine distinct account counts at a single
width. Do not change a selector or pad the messages. Preserve the prior
Rust transcripts as controls.

## Observations

The [keeper recipe](../tests/check_keeper.py) links tags 62, 63 and 5.
Tag 5 has three fixed widths, all with exactly three accounts.

| Bytes | Hints | Checked profile |
|---:|---:|---|
| 10 | 0 | [Refreshed portfolio, close or expiry](DISTRESS.md) |
| 13 | 1 | Empty target or [one active leg](ACTIVE.md) |
| 16 | 2 | Two distinct empty books, flat target, one segment |

Keep the largest handler last for the dispatcher's signed 16-bit branches.
The first combined build mapped a contradictory embedded hint count to
custom error 9. Rust rejected it as invalid instruction data. The new
handlers explicitly check the count using the latter error. A later
malformed message reverses both earlier observations in the transaction.

The 451,800-byte keeper image has digest
`74c0c42fa273528f856475c51fb11b17493c07c4fed1e28e2251854ab1f286d4`.
The combined suite compares 38 commits and 38 rollbacks, followed by 24
comparisons for marking, refreshing and liquidating in one transaction or
in stages. It also replays the original 278 mark observations, 281 active
cases, 50 distress cases and 10 separately constructed expiry cases.
The suites reuse histories and some observations. Do not add these counts
as unique cases.

The [external recipe](../tests/check_observations.py) handles tags 34, 62,
63 and 5. It selects the single-feed Crank by its fourth account at the
13-byte width. It also accepts a single manual observation and flat pairs.
Earlier code sharing split a write across regions that the linked checker
could not validate. This recipe keeps outlining off and verifies the
actual 174,664-byte executable with digest
`49a728aa18de78e9624f0f0730cb6eb57e645f9219f2b77bff02af1edf73dc34`.
The tests exercise assets 0, 2 and 13 against 3- and 14-instrument markets.
They compare 46 commits and 146 rollbacks including compound errors. The
first version checked the supplied key before its owner or after reading
the price. The revised order checks store owner, feed identity, format,
age and then the answer. Configuration compares the entire tentatively
stored key to the account key. A later rejection reverses the writes.

These are local synthetic Chainlink-format accounts and complete Rust
market snapshots. No RPC, real price service or production deployment is
involved. The trusted sysvar supplies seconds and slots. Only fresh,
unscaled six-decimal quotes in the supported price range are accepted.
After-hours fallback, other providers, multiple external legs, exposed
books on external prices, arbitrary hint counts and shared reward accounts
remain outside the profiles. Neither image covers the whole market lifecycle.

## Reproduction

Set `ROOTBIT_HOME` to Rootbit `ce28518718a2216a30cd66786b76a5ebc5136750`.
Run the following commands with the pinned VM and solver. Supply the
[reference build](INTEGRATION.md) as the extra argument `build` to the
first two scripts to compare live. Append `--reference-only` to capture
the Rust digests without executing the candidate.

~~~sh
python -I tests/check_observations.py
python -I tests/check_keeper.py
python -I tests/check_write_frames.py
python -I tests/check_linked_frames.py
~~~
