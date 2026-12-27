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
post-reduction position bitmap in the comparison. Unobserved books and
the token vault must stay unchanged. An error after the crank must
roll back the whole transaction except for fees.

Start every new case from public initialization and trading instructions.
Keep the original three-mark transcript unchanged and compare images with
and without outlining. A disagreement at a full compute meter remains a
different receipt and must be tracked separately.

For an initial loss refresh, allow replacing exactly one active mark
with an idle manual book when all stored instruments have fresh,
unclipped adverse targets, fee and funding rates remain zero, and
the first stored position is still observed. Keep the omitted instrument
at the committed price and include its original notional in both margin
sums. Preserve every byte of that book, position and backing. Move only
the idle book's asset slot. Increment the risk and revision counters for
the observed active subset. Reject a missing first position as in the
reference and retain the old exact-set rule on later stages.

The original four-position discrepancy must produce the previously
frozen Rust receipt, including its signed bytes, with three funded losses.
Exercise different omitted positions and hint orders. Compare failure
after the partial refresh against the same untouched initial snapshot.
Keep explicit boundaries for unequal counts, multiple omitted positions,
mixed gains, nonzero funding, adaptive oracle profiles and follow-up
servicing of a partially refreshed certificate.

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
Check spare records through the sixteenth physical leg. Build a separate
set of stored instrument indices while processing the legs in storage
order. Reject a repeated index. The intersection of the stored and
requested sets must have size `count` or, on the first refresh only,
`count - 1`. Since both sets have the same size, exactly one idle book
must be observed in the latter case. Scan the spare books using the
stored set, verify empty open interest and sum every insurance budget
once. This prevents the omitted exposure from being treated as idle.

Under these preconditions a losing refresh changes the risk epoch by
the number of observed positions and the mark revision by twice that
number. Skipping one position leaves its K, credit and mark untouched.
After a complete refresh, the peer can use the new backing. A separate
liquidation starts from the debtor's earlier certificate. It reserves
the maintenance of every leg except the first and uses the
[existing inverse formula](MANY_LIVE.md) only for that first leg.
A full reduction clears its bit and decrements
the blocker count once. All other position bytes remain unchanged.

## Evidence and boundaries

The [new replay](../tests/check_variable_legs.py) uses fourteen configured
instruments in thirty-two allocated slots. The initial series covers each
count from four through fourteen, both debtor identities, descending and reversed
hints, a rotated order on the peer, nonintegral per-leg losses, nine
partial reductions and two full reductions. It checks malformed lengths,
contradictory counts, high bytes, unsupported feed declarations, duplicate
instruments, out-of-range indices and late failure. The pinned reference
digest over 129 commits and 88 rollbacks is
`8761c21f49e4b912f832b69510f6dde93266961f8ef4c8225739d4bb3b6fe84d`.
The test still asserts this prefix digest before adding the partial cases.

For each width from three through thirteen, replace each stored instrument
in turn and check both hint orders. A fourteen-position portfolio leaves
no idle book. Omitting the first position returns `Custom(22)` for these
histories. Each other omission commits. The tests check every byte of the
omitted leg, its book, all untouched books and the observed idle book.
They recompute gross notional, both margins, deficit, backing, cash and
revisions. A duplicate hint in a second instruction checks rollback.
Including five public setup transactions for width three, these cases
add 159 commits and 33 rollbacks. The full digest over 288 commits and
121 rollbacks is
`71ee6ad06480311326fe03963be60890d9d3a3b2f6e9abf00c717c1f2bdd4224`.
Six additional local guard checks perturb the idle or omitted book and
require refusal. Artificial states stay outside the common digest.

The [three-position replay](../tests/check_many_live.py) remains separate.
Both series matched the live Rust image for a linked subset of public
entry points with compact arithmetic. The images measured 532,712 bytes
with outlining and 711,312 without it. Each build reproduced 378 commits
and 145 rollbacks across the two series.

To isolate the wire policy, link just this one source with long dispatch,
wire variants, outlining, repeated-region sharing and matching by
content enabled. Without the policy the source accepts only a 52-byte
instruction. Adding it enables all twelve lengths. With compact arithmetic disabled,
the two ELFs measure 172,360 and 172,760 bytes. With compact arithmetic
the pair measures 106,016 and 106,416 bytes. Supporting eleven extra
lengths adds 400 bytes in each case. The record checker reports
67 word writes covered by 43 typed assignments. This measures the
isolated route. Sharing with unrelated handlers can change its incremental
size in the full program.

For open instruments 13, 12, 11 and 10, replacing the final hint with
idle instrument zero now reproduces the frozen Rust receipt
`70b6cf9145fe13f5e34824378e60739dcdbb387de13809a6c691cdccc55f1800`.
Both programs leave the fourth mark at 1,000,000 and debit 90,000,009
atoms. Only the observed idle book's asset slot changes within its record.

**Two wider cases still differ.** On the same four positions, sending
only 13, 12 and 11 debits 90,000,009 atoms in Rust. Sending 13, 12, 1 and 0
debits 60,000,003 atoms in Rust. The checked route rolls back both with
`Custom(21)`. The diagnostic freezes these four distinct receipts outside
the common transcript and compute totals. Servicing a partial certificate
again also remains outside the profile.

These cases retain the fee, funding, freshness, initial state and first
liquidation restrictions of the three-position experiment. The replay
opens fourteen positions across a sequence of trades. This evidence
does not cover arbitrary sparse portfolios, repeated liquidations on
this route, mixed directions of PnL in this route, or all operations in
one transaction.

From the port checkout with the [pinned environment](ECONOMIC_CYCLE.md#reproduce),
run `python -IB tests/check_variable_legs.py build` to compare against
Rust or omit `build` to replay the frozen digest.
