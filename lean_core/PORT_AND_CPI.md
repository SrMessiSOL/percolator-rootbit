# Port and CPI evidence

> Historical record for the 54c7ebe ABI. Reproduce these numbers and limits
> from [84c1302](https://github.com/SrMessiSOL/percolator-rootbit/tree/84c1302d6ece68b27dcb60697a200261ab083746).
> See [current scope, commands and verification evidence](REFERENCE.md) for 521fd3c.

Compiler pin: `SrMessiSOL/rootbit@6167fde2b7ed0e6f98ee5539443c8be95abd6460`.
Reference: `aeyakovenko/percolator-lean@54c7ebe641d4ea6b3f3f0e343fb0c023d74c83cd`.
The historical ELF and compiler remain comparison controls, not a language fork.

## Port stage

`tools/port_cli.py` lowers exactly one supported family of LeanSVM Handler
forms: one fixed-size writable marked record, a signer, a key source, an
owner equality guard, key assignment, and a clock event. Record extents,
selector, field offsets and custom error codes come from the Lean text.
The small ABI profile supplies identifier aliases and the existing dispatch
error conventions; dispatch, alias checks and runtime guards remain the
canonical compiler and existing bundle profile's responsibility. This is
a source-text subset frontend, not a Lean elaborator; the source and relevant
import semantics are trusted at the pinned revision. CI requires exact byte
identity with the real SetMatcher Rootbit source then recompiles the full
Core on the unified compiler. A second unrelated synthetic handler is also
generated and compiled. Unsupported handler forms fail instead of emitting
a stub. All other handlers remain manually ported.

## CPI and proof stage

The existing linked-effects checks and differential regression tests are
retained. An independent observer decodes classic SPL TransferChecked
receipts in the continuous local-bank history and reconciles exact amounts,
mint, source authority, destination, balances, initialization and rollback.
This includes distinct Lean, Rootbit and comparison-bank observations.
The observer only covers the fixture's ordinary token accounts and watched
state; arbitrary token programs, extension state and external matcher
semantics are not certified.

Z3 discharges five arithmetic obligations for the transfer relation under
unsigned-64 bounds: no overflow or underflow, conservation, exact deltas,
and coverage preservation under corresponding liability updates. There is
a satisfiable domain and a missing-credit negative control. This proves
the model, not that every execution of the ELF implements it. Receipt
reconciliation is concrete executable evidence, not a universal theorem.
CI also exercises the existing canonical standalone decision certificate
as a toolchain regression, not as evidence of Percolator certification.

Still open: general Lean elaboration/porting, semantic proof of all Core
paths, composition of caller and external CPI contracts (including nested
and token-extension behavior where needed), full independent review and
signed integration. No deployment, no changes to main, no new dialect.

## Second frontend stage and per-selector evidence

The frontend now also accepts fixed scalar snapshots of a marked record,
typed projections (including packed word slices checked against declared
field offsets), ordered conjunctions of unsigned scalar predicates,
checked subtraction, fixed field changes and preserved packed-header
members. The clock/record ABI profile contains names and opaque-range
labels, not numeric offsets or operation-specific code. This supports
StartWindDown and an independent registry fixture, in addition to the
previous key-copy family. Unsupported source constructs remain rejected.
This is still a text-subset frontend, not a general Lean elaborator.

The new independent promises for the two generated sources prove admission,
availability in the modeled valid environment, selected post-state and
event values with mathematical bit-vector expressions (eight source-model
claims). In particular the clock predicate is stated independently as a
widened sum, not the source's two checked subtraction guards. The exact
linked field-frame checker verifies each of the two declared write frames
against the final field-ranges ELF. These are separate evidence layers:
the source-level proof does not certify ELF computation, clock behavior,
exact errors, transaction liveness or arbitrary caller behavior. The
23-selector JSON manifest is derived from the pinned upstream dispatch rows
and binds every selector to all linked entry variants, without labeling
unproved semantics as certified.

The CPI composition model proves an inductive successful/rolled-back
transfer step under classic transfer and atomic-bank assumptions, with
non-vacuous receiving and paying cases. This does not prove arbitrary CPI
callee bytecode. The existing real local-VM receipt reconciliation remains
in place. No compiler source or default profile changes, no new language
dialect, and no network deployment.
