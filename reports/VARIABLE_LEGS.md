# One checked handler for a counted set of marks

## Contract before implementation

Use the V16 tag 5 wire format with its ten-byte prefix, count at byte
nine and three little-endian bytes per hint. Accept three through fourteen
distinct zero-feed observations for fresh matched positions. The pinned
decoder permits sixteen hints, but the current public setup and mark profile
support fourteen configured instruments. Shorter counts retain their own
existing routes. Never access absent bytes, accept duplicates or discard
extra bytes. Validate the signed transaction, fee, exact error and index,
inner calls and account contents against the pinned Rust build.

Keep one source and one linked body regardless of cardinality. Express the
maximum suffix as a byte array in checked source and use a counted input
contract in the link recipe. Match hints as a set. Revalue and select the
first position for liquidation in storage order. Include the opening margin,
updated maintenance, realized loss, funded gain, risk epochs, blockers and
post-reduction position bitmap in the comparison. Spare and unrelated books
and the token vault must stay unchanged. An error after the crank must
roll back the whole transaction except for fees.

Start every new case from public initialization and trading instructions.
Keep the original three-mark transcript unchanged and compare images with
and without outlining. A disagreement at a full compute meter remains a
different receipt and must be tracked separately.

## Design

The [handler](../src/many_live_v16.root) declares `hints:u8[42]`. The
bundler policy `counted_inputs={body: ("count", "hints", 3, 3)}` selects
the same body for all twelve supported lengths from 19 through 52 bytes
in steps of three. An ordinary standalone compilation without that policy
requires the full-width input. The economic build uses the policy for
both linker modes.

A bounded scan checks the high byte and feed count of each hint before
forming the instrument set. High bytes must be zero in this profile.
Every new low byte must identify an unset bit. A second bitmap of the
form `2**count - 1` identifies the dense prefix of stored positions.
Check spare records through the sixteenth physical leg. Scan idle books
to verify that all positions are accounted for and that the insurance
budgets sum exactly. During revaluation, consume each stored instrument
from the hint set once. End with no bits left. This preserves position
order independently of instruction ordering.

Under these preconditions a losing refresh changes the risk epoch by
the number of positions and the mark revision by twice that number.
The peer refresh uses this new backing. Liquidation begins instead from
the debtor's earlier certificate, reserves the maintenance of every leg
except the first and uses the [existing inverse formula](MANY_LIVE.md)
only for that first leg. A full reduction clears its bit and decrements
the blocker count once. All other position bytes remain unchanged.

## Evidence and boundaries

The [new replay](../tests/check_variable_legs.py) uses fourteen active
instruments in thirty-two allocated slots. It covers each count from
four through fourteen, both debtor identities, descending and reversed
hints, a rotated order on the peer, nonintegral per-leg losses, nine
partial reductions and two full reductions. It checks malformed lengths,
contradictory counts, high bytes, unsupported feed declarations, duplicate
instruments, out-of-range indices and late failure. The pinned reference
digest over 129 commits and 88 rollbacks is
`8761c21f49e4b912f832b69510f6dde93266961f8ef4c8225739d4bb3b6fe84d`.
The [three-position replay](../tests/check_many_live.py) remains separate.
Both digests were reproduced by the same linked public-entry test image,
first with all three optimization options and then with them disabled.
That is 219 commits and 112 rollbacks across the two series per build.

To isolate the wire policy, link just this one source with long dispatch,
wire variants, outlining and repeated-region sharing enabled. Holding
the source fixed, omitting the policy accepts only a 52-byte instruction.
Adding it enables all twelve lengths. Holding compact arithmetic disabled,
the two ELFs measure 168,752 and 169,152 bytes. Supporting eleven extra
lengths adds 400 bytes. The same increase was measured with compact
arithmetic enabled. The linked frame checker reports one counted
handler, 66 word writes and 42 typed assignments. This measures the
isolated route. Sharing with unrelated handlers can change its incremental
size in the full program.

**A partial observation can still differ.** For the four open instruments
13, 12, 11 and 10, replace the final hint with idle instrument zero. The
Rust program updates three marks, leaves the fourth at 1,000,000 and
debits 90,000,009 atoms. The checked route rejects the unobserved active
book with `Custom(14)` and rolls back. The diagnostic pins both receipts
outside the common transcript and compute totals. Supporting this case
requires modeling untouched marks, funding and certificate revisions for
partial observation sets. Removing the idle-book check alone would admit
inconsistent book and budget states.

These cases retain the fee, funding, freshness, initial state and first
liquidation restrictions of the three-position experiment. The replay
opens fourteen positions across a sequence of trades. This evidence
does not cover arbitrary sparse portfolios, repeated liquidations on
this route, mixed directions of PnL in this route, or all operations in
one transaction.

From the port checkout with the [pinned environment](ECONOMIC_CYCLE.md#reproduce),
run `python -IB tests/check_variable_legs.py build` to compare against
Rust or omit `build` to replay the frozen digest.
