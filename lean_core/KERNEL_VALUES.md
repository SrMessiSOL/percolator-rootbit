# Kernel constructor and scalar provenance

The pinned Lean exporter writes a separate constructor sidecar from actual
`ConstantInfo.ctorInfo` (inductive name, parameter count, field count, type
root). The old graph's structure and historical artifact are retained.
For a trusted fresh export the Port CLI's `kernel-effects --constructors`
option checks sidecar identity/type/arity, reduces direct projections and
transparent one-argument projection declarations using original
de Bruijn scopes, then identifies typed prior scalar producers or exact
numerals. No constructor is recognized simply from its suffix.

For direct CPI this permits ordinary Rootbit invocation emission when
loader positions and typed variable bindings are known. Source positions
are preserved, including a duplicate writable PDA authority. Constant
u32 little-endian seed bytes must round-trip through a UTF-8 literal;
a key-pointer seed must resolve to the original account key and bump to
an explicit byte. Use the existing sign_with form; no language extension.
The isolated fixture binds SSA producers to input variables: it does not
prove or implement their original loads or the full Core handler. CPI
formal effects, privilege and rollback proofs are not inferred from
synthetic signed LiteSVM replay.

The previous Resolve per-admission run was inconclusive in linked
OnlyIf predicate 13 and standalone Works. The next common compiler
revision 4b7d8c60bcc6a8b56e73245a1b83bfea3b73f582 adds a conservative QF_LIA bridge; only abstract UNSAT
is accepted. All active experimental jobs use this pin; original
measurement baselines remain frozen. Verify all evidence in GitHub Actions.
