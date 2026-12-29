# InitDex promises

## OnlyIf

Only a signed, writable, program-owned, 80-byte DEX with a zero first word
may initialize. Its payer must sign and be writable. The writable vault
must be the canonical PDA for "dvlt" and the DEX key. The 82-byte classic
SPL mint must be initialized. A freeze authority requires explicit consent.
The wire message contains exactly selector 0 and a flag equal to 0 or 1.

## Works

Assume six distinct accounts, an empty System vault, a valid mint, enough
funding for any shortfall, standard System and classic SPL programs, a
supported rent schedule and sufficient compute. Initialization must work
for a new DEX or one with dirty bytes after the zero word. Pre-funding all
or part of the vault never requires a second full rent payment.

## Effect

The payer supplies only the shortfall. The 165-byte vault holds the quote
mint and is its own authority. The DEX contains PDEX, the canonical bump,
mint decimals, freeze consent, one zero byte, the mint and vault keys and
next market ID 1. The slot event follows successful token initialization.
Any failure rolls back the entire transaction apart from the fee, including
prior creation and prior successful initialization in the same transaction.

## Evidence

Set ROOTBIT_HOME to the matching compiler checkout. From this repository
run `python -I tests/test_init_dex.py` with solders and z3 installed.
It generates the standalone image twice and checks the exact linked
stores for all eight DEX fields. It replays the independently defined
42 cases from `scale.matrix.lean_init` on the pinned Lean executable and
on both Rootbit register allocation configurations. The integrated
runner also passes the full Core image through `init_dex.measure(image)`.

The oracle checks signed transaction identity, account bytes, balances,
fees, error code and instruction index, ordered inner calls, events,
return data and rollback. The 42 histories include 10 commits and 32
rejections, four after an earlier instruction succeeded. CU are counted
separately. All cases run in fresh local LiteSVM banks.

The 42 original cases passed before the two-fault sweep. Of the 66 pairs
of 12 faults, two were already in that suite. Fourteen pairs initially
returned a different error. Checking the DEX marker with the first account,
honoring writable checks before signatures, completing permission checks
before reading the mint, pinning the callees before CPI and mapping duplicate
roles restored agreement. The extended run checks 106 distinct histories
using `init_dex.measure(image, precedence=True)`.

This covers the tested mint encodings and precedence pairs. General aliases,
arbitrary combinations of invalid inputs, alternate rent multipliers,
CU exhaustion and a live network deployment remain outside this claim.
Fixed-field inspection verifies write locations. It does not establish a
formal refinement proof for the numeric values or the external calls.
