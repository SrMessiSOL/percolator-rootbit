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
