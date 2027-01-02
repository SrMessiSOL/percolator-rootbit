# Elaborated-source import stage

The experimental Port frontend now has a separate Lean-kernel acquisition
stage. The workflow builds the pinned upstream Core with Lean 4.36.0
(release SHA-256 checked) and its pinned LeanSVM dependency, then visits
the actual elaborated dispatcher, the named entry definitions, and the
transitive domain definition closure. It exports a shared expression DAG
with binder types, references, literals and definition bodies; the
`verifiedBody` node retains its normalized expression and declarative
specification, with its equality proof explicitly omitted. Imported Lean
definitions were elaborated by Lean; the exported JSON is not a portable
proof certificate. Nontransparent bodies and external libraries remain
visible and unresolved. No encoding is emitted as a Rootbit binary.

The same exporter runs against an independent two-row typed fixture.
The Python validator only checks graph integrity and selector coverage;
it is not an implementation of Lean or Rootbit. The next stage is typed
translation of this representation into the existing Rootbit IR and
verification with the unified compiler. The existing two textual ports
and exact linked evidence remain unchanged until that translation passes
their byte and behavioral regression gates.

## First typed scalar lowering

The experimental `port_cli.py kernel-word graph.json --selector N -o case.root`
mode reads the elaborated kernel DAG, not Lean source. It only accepts pure
UInt64 functions with explicit types, transparent acyclic named helper
calls, literal Nat conversion, and the exact UInt64.add/sub/div/mod
primitives. It emits existing checked Rootbit syntax. Lean wrapping and
zero-divisor semantics are represented explicitly, not confused with
Rootbit's checked arithmetic. Unsupported terms are not lowered. The
synthetic result-account ABI is a local test harness, not a SolanaM handler
ABI. The independent Lean oracle executes boundary inputs, the unified
compiler builds exact ELF bytes, and a separate promise certifies each
result-account state. No Core selector is counted as migrated by this fixture.

## SolanaM sequencing stage

`port_cli.py kernel-effects graph.json -o plan.json` makes the kernel
monad's sequencing explicit. Canonical SolanaM binds are normalized into
ordered SSA-style effect nodes with exact result type references. An
effectful conditional has separate branch sequences and explicit results;
each value expression retains its original DAG node and de Bruijn
environment. The checked-dispatch wrapper and verifiedBody specification
remain attached (proof omitted). Calls to the identified SPL transfer and
initialization operations remain unresolved, as do all other leaf calls.
This is an importer-internal plan, not a second Rootbit language or an
executable translation. The pinned Core export is used for the CI test;
a fresh upstream export should be checked again before using a new revision.

The CPI descriptor stage independently records canonical SPL program ID,
ordered account metas, wire payload widths and signer seeds for the pinned
LeanSVM TransferChecked (including its signed form) and InitializeAccount3
APIs. It requires a preceding token-program check of the same SSA handle on
all represented paths; callee identity at invocation, privilege forwarding,
argument lowering and callee effects still need proof. Once a typed
resolver supplies concrete Rootbit roles/values, the direct transaction
signer and initialization forms emit ordinary `invoke` source. The
independent fixture bindings are not generated Core bindings. PDA seed
lowering refuses to guess. No Core CPI is counted as certified.
