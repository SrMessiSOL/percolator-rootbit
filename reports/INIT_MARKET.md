# InitMarket isolated trial

## Contract before implementation

For tag 0, consume the original 219-byte message and the admin, market and
classic SPL mint accounts. Check the signer, market permissions and owner,
mint encoding, wrapper bounds, prior initialization and engine configuration.
On success replace the entire market image, including dirty uninitialized
bytes. Install the admin, mint and group identities, clock slot, price, engine
defaults, counters, oracle profiles, and per-market asset, credit and backing
identities. Initialize profiles for all allocated slots and engine records only
for configured ones. Reject reinitialization and restore all accounts on error.
Compare exact account images, errors, fees, CPIs and signed transaction bytes
against the pinned Rust v16 ELF. Meter CU separately.

The pinned language allows dynamic reads but writes into statically declared
owned regions. Start with fixed capacity and test multiple capacities in
separate binaries before drawing conclusions about a variable-length port.
Keep this experiment out of the integrated dispatch. A wrong account size
must never be accepted just because the first slot fits.

## Experiment and observed limitations

The source follows the [pinned upstream revisions](../NOTICE.md), in particular
`v16_program.rs` lines 5485–5600 and 2081–2147, the mint decoder at 11970,
and `v16.rs` lines 3073–3130, 3632–3678, 6221–6245 and 6474–6526.
[InitMarket](../src/init_market_v16.root) describes the 1,190-byte header
and a packed 1,797-byte slot. It writes the wrapper and engine using typed
views and applies the port's existing engine configuration checks. An
initial compile failed because a price input shadowed an included local.
Naming the input `initial_price` keeps both values distinct.

The [runner](../tests/check_init_market.py) varies just the declared size
of the slot byte region before compiling each separate artifact. The
compiler is unchanged for the baseline. The 32,679-byte packed layout limit
allows at most 17 allocated slots with this representation. Upstream caps
the configured portfolio asset count at 14 independently of allocation.
This approach does not support variable-length market accounts within a
single ELF. A checked mutable view of a runtime-sized account region would
address that gap. Evaluate bounds, alias restrictions and clearing behavior
on a second program before adding a language feature.

With the pinned compiler, owner mismatch through `owned_by_key` returns
`InvalidAccountData` before the enclosing `require` can report the specified
custom error. Rust reports `Custom(10)`. The program supplies the existing
`owner.mint` ABI mapping and the regression checks the exact five baseline
differences. An alternate mode requires zero differences in this corpus
when testing a compiler that honors the mapping.

## Local v4 owner regression

With the [local v4 compiler](JOINED.md) and --mapped-owner, all 233
same-size pairs agreed, including all five wrong mint owners. Each
capacity still requires a different ELF and the five larger-layout controls
still reject. Keep the status fix separate from layout coverage.

## Evidence with the frozen compiler

Follow [reference setup](INTEGRATION.md#prepare-the-reference-and-local-vm)
and point `ROOTBIT_HOME` at the intended checkout. The runner requires a
local reference ELF and verifies its digest. Use the second invocation only
with a compiler implementing the named owner check.

~~~sh
python -I tests/check_init_market.py build
python -I tests/check_init_market.py build --mapped-owner
~~~

The pinned baseline reproduced 30 commits and 203 rollbacks in 233
same-size pairs. All five owner mismatches rejected on both sides. The
other 228 pairs agreed on all compared outputs. Separately, each artifact
rejected one **valid** market with one extra allocated slot which upstream
accepted. These five known coverage differences are mandatory controls.
Neither the 233 pairs nor the five extra probes enter integrated totals.

Each baseline ELF measured 101,144 bytes. The table shows only the
nonzero-prefilled market fixture at slot 1234. A loop over 64-bit words
clears the slot region before field assignment. CU cost grows rapidly.

| Allocated | Configured | Reference CU | Rootbit CU |
|---:|---:|---:|---:|
| 1 | 1 | 4,781 | 10,451 |
| 2 | 2 | 5,265 | 16,098 |
| 5 | 5 | 6,714 | 33,019 |
| 14 | 14 | 11,063 | 83,762 |
| 17 | 14 | 11,171 | 98,703 |

These fixtures cover standard classic SPL mint encodings, field boundaries,
dirty market initialization, reinitialization, account roles and wire length.
The driver checks full market equality plus selected independent field
postconditions. It does not establish equivalence for arbitrary fee envelopes,
mixed invalid inputs, aliases, clock syscall failure or a constrained CU
budget. A static size guard can reject before mint or wrapper validation.
Keep tag 0 out of the nine-selector coverage count.
