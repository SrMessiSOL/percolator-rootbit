# Core abe5eed and the 24-operation port

This experimental project targets [Core's own promises and assumptions](https://github.com/aeyakovenko/percolator-lean/blob/abe5eed176d2a18e48cf4c430c3c76d571fc74ee/AUDIT.md).
Keep it off production networks. The 23-operation comparison below is historical.

| Input | Revision or exact artifact |
|---|---|
| Profile base | [c181504](https://github.com/aeyakovenko/percolator-lean/tree/c181504fb2c70973228c80f42039c1ab40f8b41e) |
| Lean source and audit | [abe5eed](https://github.com/aeyakovenko/percolator-lean/tree/abe5eed176d2a18e48cf4c430c3c76d571fc74ee) |
| Unified Rootbit producer and retirement VM | [8b78fb6](https://github.com/SrMessiSOL/rootbit/tree/8b78fb60996ab2a9350a9756d59343a11396237d) |
| Independent fixed-layout verifier for the five other selectors | [449fcdc](https://github.com/SrMessiSOL/rootbit/tree/449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a) |
| Lean Core | 260,200 bytes · `4bb51399a2b554d185b2802cb9fbe683bf9bbc5d86d276ca96e814b7717ffdf8` |
| Generated Rootbit program | 581,920 bytes · `6ee612a039bb204731844fb82b59a3b64ea6d219e169282a37322cc59c5f57ad` |

## Reproduce the current comparison

Use the three GitHub Actions workflows below. The [generation job](../.github/workflows/lean-unified.yml)
checks out the port, `lean-reference` at the profile base, `lean-latest` at the
reviewed Lean revision, and `rootbit` at the producer revision. In that workspace
the strict build uses Python 3.13, assertions enabled and the pinned dependencies.

```sh
export ROOTBIT_HOME="$PWD/rootbit"
python -m pip install --no-deps --only-binary=:all: --require-hashes \
  -r rootbit/tools/security/z3.lock -r rootbit/tools/security/litesvm.lock
python -I port/lean_core/build_port.py lean-reference --candidate lean-latest -o current
echo "6ee612a039bb204731844fb82b59a3b64ea6d219e169282a37322cc59c5f57ad  current/program.elf" | sha256sum -c -
python -I port/lean_core/audit_index.py lean-latest current --current
python -I port/lean_core/certify_dispatch.py lean-latest current
```

The CLI checks changes to the base schemas before reading the candidate's
dispatcher, records and implementations. Its strict candidate mode forbids
manual fallback and additional modules. The build contains 24 bindings and
23 distinct source files because deposits into insurance and buffer share
one source. The [kernel workflow](../.github/workflows/lean-elaborated-candidate.yml)
checks all elaborated dispatch rows and selected CPI data flows independently.
The CLI still translates a reviewed source subset using explicit profiles.

The [reference workflow](../.github/workflows/lean-reference.yml) builds Lean
4.36.0 Core with lean-svm 8393f43 and upstream `--certify`, or restores that
build from the revision cache. Each run checks size, digest and programs.json.
It builds the Rootbit image again, checks the same digest and replays identical
signed transactions in isolated LiteSVM banks. No external funds or RPC.

## What the 24-operation evidence covers

| Artifact | Claim and boundary |
|---|---|
| `current-core/project/review-index.json` | Every selector maps to its Lean implementation, named promises, generated source and linked IR. The index gives locations, not proof credit. |
| `current-core/project/only-listed.json` | Exact PC-zero scanner, loop progress, all 24 mismatch jumps and a nonzero exit for empty instructions and the other 232 bytes. Assumes valid serialized loader records. It says nothing about success of a listed operation. |
| `current-certificates/current-evidence.json` | 18 fixed ABI scopes across selectors 2, 5, 14, 16, 19, 22, 26 and 27. Checks admission in both directions, effects and events on the supplied ELF. Three closure contracts additionally check exact first errors for distinct accounts and recipient data sizes 0, 3 and 128. Resolve has an additional one-step balance lemma. |
| `current-sources` job and `current-core` walk reports | Conditional source checks cover initialization, pricing, credits, withdrawals, walks, clearing, claims, grouped trade and takeover control. The checks use explicit premises on loaded accounts, arithmetic, settlement, callback results and external programs. |
| `current-differential` | The 86-transaction control overlaps the 87-transaction public-exit history. The latter covers all 24 operations, 82 commits and five rollbacks. Only this history contributes to `history-costs.json`. Separate seeded tests cover liquidation boundaries, funded rescue, SPL receipts, account aliasing and dispatch. |

Selector 12 can remove a position with a thin lock under the new settlement
conditions. Selector 27 can then pay out the full portfolio rent to a distinct
writable account, without either account signing. It requires a bankruptcy
word equal to one, four empty balances and all eight slots inactive. A deposit
or withdrawal clears the word. Duplicate accounts fail at entry with code 1
before the body-level distinctness test. The previous build returned 109.

The exact build is larger than the Lean reference. Compare CU at equal budgets
on the same signed messages. Neither a smaller binary nor a speedup is claimed.
The current work leaves full reachable-history proofs, including Headline,
Never, Exit and NoFreeRide, arbitrary external calls and complete compiler
refinement open. None of the scope counts establishes formal parity.

## Historical comparison at 521fd3c

The rest of this file describes the separate 20-of-23 milestone at
[89faf3d](https://github.com/SrMessiSOL/percolator-rootbit/tree/89faf3de5f5f736fef975a72332deef7a557d4c8).
Use that checkout to reproduce these older commands and figures.

This is the experimental Core port. Do not use it with real funds.
The [upstream review guide](https://github.com/aeyakovenko/percolator-lean/blob/c181504fb2c70973228c80f42039c1ab40f8b41e/AUDIT.md)
defines the program, its promises and the hypotheses for each promise.
The acceptance target is parity with those statements and their scope.
A successful replay, a generated handler, and a proof have separate meanings.

## Pinned inputs

| Input | Revision |
|---|---|
| Percolator Core | [521fd3c22984bb6dfc2274e93d0501729fb761ca](https://github.com/aeyakovenko/percolator-lean/tree/521fd3c22984bb6dfc2274e93d0501729fb761ca) |
| Core review guide | [c181504fb2c70973228c80f42039c1ab40f8b41e](https://github.com/aeyakovenko/percolator-lean/tree/c181504fb2c70973228c80f42039c1ab40f8b41e) |
| lean-svm | [8393f43f591e5caf7a0b4e68725d0d231bc7bc44](https://github.com/aeyakovenko/lean-svm/tree/8393f43f591e5caf7a0b4e68725d0d231bc7bc44) |
| Lean | 4.36.0 |
| Shared Rootbit with linked proof support | [449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a](https://github.com/SrMessiSOL/rootbit/tree/449fcdc73f5f0ccf3df4e62d7eb32b5d712f568a) |
| Unified CLI and SDK compatibility build | [8e9d1820617833bec9a7260a8fb23917e7ae7504](https://github.com/SrMessiSOL/rootbit/tree/8e9d1820617833bec9a7260a8fb23917e7ae7504) |
| Linked-client compiler compatibility build | [542e5aa8ab029565c204ae90226eac12cf3fa593](https://github.com/SrMessiSOL/rootbit/tree/542e5aa8ab029565c204ae90226eac12cf3fa593) |

The comparison job checks that the review revision changes only AUDIT.md and OPS.md
relative to the compiled commit. All three Rootbit revisions are experimental. The CLI and SDK line and the linked verifier
have separate commits. CI compares the first two emitted files directly and independently verifies the third against the pinned digest. The compiler is external
to this repository. No language syntax, backend or optimizer is added by this port.

The [reference workflow](../.github/workflows/lean-reference.yml) builds the pinned
entry point with upstream `--certify`. On every run it checks the published size and
SHA-256 in programs.json. The checked-in [ELF](fixtures/core-521fd3c.elf) came from
[the independent build](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52868761012).
It is used only as a comparison executable. The old chain fetch script and prior
benchmark tables apply to [84c1302](https://github.com/SrMessiSOL/percolator-rootbit/tree/84c1302d6ece68b27dcb60697a200261ab083746).

The market account now has 472 bytes. The wind-down slot is at byte 456 and the
minimum buffer share is at 464. CreateMarket expects 217 instruction bytes.
Resolution needs a later slot, including after forced wind-down. The new backing
conditions for insurance and buffer payouts apply to this reference.

## Run the project

Use [Unified Core 521fd3c](../.github/workflows/lean-unified.yml) on the experimental
branch. It checks out all inputs, installs the locked solver and LiteSVM wheels,
and produces a unified-report artifact. Python 3.13 runs with assertions enabled.
The following commands correspond to that job, from the application checkout.
Use clean sibling checkouts at the revisions above and fresh output directories.

```sh
export ROOTBIT_HOME="$(cd ../rootbit && pwd)"
python -m pip install --no-deps --only-binary=:all: --require-hashes \
  -r "$ROOTBIT_HOME/tools/security/z3.lock" -r "$ROOTBIT_HOME/tools/security/litesvm.lock"
python -I tools/port_cli.py project lean_core/port-project.json ../lean-reference \
  --additional port-payouts.json --additional port-tuple-candidate.json --additional port-walk.json \
  --inventory -o inventory
python -I lean_core/build_port.py ../lean-reference --allow-partial -o mixed-build
python -I lean_core/integrated.py --output control.elf --costs costs.csv
```

The first command after installation creates the translated sources and
`inventory.json`. The second uses the same project and Rootbit's standard linker,
retaining the application ABI policy from [integrated.py](integrated.py). Its
`build.json` identifies the manual rows, source and typed IR digests, linked
locations, compiler revision and ELF hash. A partial executable is always named
`partial.elf`. Without the explicit partial option either command refuses missing
rows before creating an output directory. No default body or success stub is emitted.

The importer recognizes a checked source-text subset of the pinned LeanSVM DSL.
Profiles specify exported names, roles, layout aliases and ABI error mappings.
It relies on the pinned Lean declarations and import semantics. The elaborated
kernel graph is an independent check of the program and its CPI operands.
It does not yet drive end-to-end generation of all handler bodies.

## Read the evidence

| ELF | Bytes | SHA-256 |
|---|---:|---|
| Lean | 255712 | `2a94fa018410792e97ab8cd5bef1de4267a45a4d18a7608510ac08040ef2ff89` |
| Integrated Rootbit control | 282248 | `9c14796772ab896597461f9385d99ab749ca55845950a0ddbb527a927ecfeae7` |
| Field ranges control | 277552 | `b0a2a978613db30b797d1fd90cf6cb1a4da6151d292ea614309def9cf2752af2` |
| Earlier CLI with five manual operations | 316264 | `e78d58c7c9b39e9f4fb93f0537ab13b8ee32b5ffb773439e492107ad55602005` |
| CLI with three manual operations | 377488 | `75b707b2f642bcf606517263afee20149c0746a46d03d6180636df294624dada` |

The unified-report artifact includes `verification-summary.json`. Each row links the
source definition, upstream review page, typed IR binding where available, and
the independently checked machine scopes. Each claim is limited to the hypotheses
of the corresponding proof. The CLI requires all translations in strict mode.
Formal parity remains a separate review decision.

The 13 base translations reproduce the field ranges control byte for byte.
The four signed payouts, price update and the two portfolio walks are independent generated implementations.
Their combined image is larger. The two-pass implementation repeats the settlement
calculations. At the 200,000 CU ceiling on the signed two-owner refresh, Lean used
11,102 CU and the generated Rootbit route used 22,524 CU. This is one case from
[the controlled replay](https://github.com/SrMessiSOL/percolator-rootbit/actions/runs/52875281283/job/163690430070). The current work measures correctness and does
not establish a performance advantage.

| Selectors | Generated input | Evidence and open work |
|---|---|---|
| 0 | Token account creation | Source checks assume funded existing accounts, a non-native mint, canonical PDA, and the System and classic SPL contracts. Initialization, signer, rent and rollback probes are separate. |
| 2 | Record constructor | Checked-source arithmetic, writes and event. The additional machine-code proof exceeded its symbolic path budget. |
| 4 | Imported tuple-valued arithmetic | 86 signed price histories including 23 rejections. Admission prefix, frame, price, slot and event checked. Funding checked on six input families. General funding equivalence remains open. |
| 5, 14, 16, 22 | Portfolio creation, wind-down, resolution, matcher choice | Fixed-ABI machine contracts cover admission in both directions, effects and events. See individual metadata sizes and clock hypotheses. |
| 6, 8, 24 | Checked credits | Typed source and classic SPL transfer obligations under declared account and external payment assumptions. |
| 7 | Trailing account lookup and signed payout | 79 withdrawal histories including active legs. Row-wise admission assumes the lookup contract. Reachable portfolio proof remains open. |
| 9, 21, 25 | Three distinct generated signed payouts | 117 payout histories. Reference-specific backing, signature and classic SPL assumptions are explicit. |
| 13, 17 | Indexed first-match close and claim | Indexed source checks under the loader and arithmetic assumptions in each proof. |
| 19, 26 | Dispatched account closures | Source closure proofs and 95 signed cases. Both bodies require the dispatcher. |
| 10, 12 | Two-pass Walk, nested records and Scalar callbacks | Both passes, conditional writes and sums come from the Lean modules. WholePortfolio, the exact closure rule and history proofs remain open. |
| 11, 15, 23 | Partial OfferCall extraction | Wire rows, individual look callbacks and a separate matcher call fragment. Fills, takeover, external matcher behavior and final updates still need end-to-end lowering. |

[Walk accounting](source_walk.py) checks the ordering, solvency decision and
sums under the contracts of the two callbacks. The callbacks themselves
are translated and tested. An independent proof of their formulas remains open.
The [matcher CPI fragment](../tools/port_offer_cpi.py) binds the request header,
access flags, writable answer account and response checks. It does not certify
an external matcher. The [first-pass generator](../tools/port_offer_views.py)
works on already located positions. It cannot stand in for the full group loop.

[Review index](audit_index.py) maps all 23 entries to the implementation hashes
and named propositions from the upstream guide. This is a reading index.
[Snapshot checks](history_promises.py) cover portfolio margin sums, recorded
money and vault coverage in enumerated local histories. [Wind-down induction](wind_history.py)
models a projection and requires correspondence with concrete transitions.
Full history obligations in Headline, Never and Exit, including all reachable states,
and complete external call semantics remain open.

[The continuous history](economic_path.py) has 86 transactions, 82 commits and
four rollbacks. The same signed transactions run against the independent Lean
binary and the compared Rootbit images. Every selector succeeds at least once.
Count the suites separately because some cases overlap across suites. Oversized
transactions remain labeled VM-only or excluded from wire claims.

The [upstream boundary](https://github.com/aeyakovenko/percolator-lean/blob/c181504fb2c70973228c80f42039c1ab40f8b41e/AUDIT.md#L125-L150)
distinguishes source theorems, native compilation checks and kernel verification
of deployed bytes. Independent linked checks here are additional scoped evidence.
No complete machine-level theorem is claimed. Keep failed or unknown obligations
visible and recheck contracts against each distinct ELF.
