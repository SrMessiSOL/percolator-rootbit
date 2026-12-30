# Port and CPI evidence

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
