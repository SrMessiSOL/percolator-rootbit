# Secondary collateral mint setup

## Expected behavior

The four-account form of V16 tag 60 can enable a second collateral mint
for an empty market while keeping its primary mint. Only the live market
authority may sign. Both wire keys must identify distinct, nonzero,
initialized classic SPL mints with the same decimals. Mint accounts are
read-only. Require zero vault, capital and insurance totals. Repeating
the same pair succeeds without changing bytes. A different primary or
an already installed secondary requires presenting the old vault to Rust.
This layout must reject that change because those accounts are absent.

Assign only the fixed secondary key. Use Rootbit's existing public-key
comparison, account owner and length checks, unpacked mint checks and
market declarations. Verify every surviving account and every market
byte against a reconstruction. A failed later instruction must undo the
change, including when it follows installation in the same transaction.
Check public initialization and rejection on funded markets separately.

## Design and evidence

The [handler](../src/secondary_mint_v16.root) checks both classic SPL
mint owners, the 82-byte layout, initialization, both option tags and
matching decimals. It reads both keys from the 65-byte instruction.
An already installed key can only remain unchanged in this four-account
layout. All validation precedes the only assignment, to the secondary
mint at market bytes 80 through 111. No new dynamic store, CPI, compiler
operation or asset-specific arithmetic is required.

The [independent replay](../tests/check_extra_tag.py) starts from empty
V16 accounts with 1, 3 or 14 configured assets in capacities 1, 5 or 32.
It checks installation at initialization and after a market authority
change, idempotence, read-only and missing-signature errors, malformed
external mint inputs, omitted previous vaults and atomic rollback after
three earlier token transfers. The 45 commits and 90 rollbacks match
the Rust-only signed receipt digest
`f0791df93bc8094b79f197b485b53da03636b7106fa3da06ed29ef46a9baff2e`.
The two linking modes also agree on this transcript.

The first isolated build used 59,024 ELF bytes with compact arithmetic.
This includes the whole market configuration validator. Measure the
full linked image separately because other routes share that validator.

## Limits

This profile excludes replacements accompanied by old vaults, duplicate
account roles and tag 61 token exchanges. Tests cover zero wire keys on
first installation when the unset secondary provides a zero key for
comparison. After installation a zero wire key supplied with a different
nonzero mint account can report a key mismatch before an invalid mint.
Multiple simultaneous faults can change the first reported error.
Registering a secondary mint does not prove that the rest of the port
can service a two-mint market.

Run `python -IB tests/check_extra_tag.py build --reference-only` to
regenerate the Rust transcript, `python -IB tests/check_extra_tag.py build`
for live comparison or omit `build` for the pinned offline replay.
