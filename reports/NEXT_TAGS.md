# Market and asset authority transitions

## Contract before implementation

Expose the pinned V16 instructions 32 and 65. Rotate the market authority
only under the current and incoming signatures. At instrument zero, carry
over precisely the five roles whose previous value matched the old market
authority. Preserve all delegates already rotated away, the rest of that
profile and every other market asset.

For an individual asset, its live cold admin can rotate any one of five
roles. A live role holder can rotate only that role. A nonzero replacement
must co-sign with the exact key supplied on the wire. Only the cold admin
role can be burned. Never turn a zero role back on by treating a zero key
as a signer. Compare the complete market image and all other accounts,
including rollback after an intervening authority write. Exercise old and
new authority use through subsequent public operations.

Reuse checked integer layouts and bounded record views. A dynamic view
cannot assign a pubkey directly. The initial design used two little-endian
u128 members and a full key check within the same invocation, with no
external call, using the existing key comparison primitives. Treat any
tentative write as uncommitted until all checks succeed. The second
independent application for these checked memory operations is covered
in the Rootbit linked record tests. No protocol-specific compiler change.

## Representation and checks

In the initial manual-mark prototype, using four u64 members per key
reduced the two-handler image from 106,800 to 79,040 bytes. With the
optional compact arithmetic pass the same comparison yielded 78,472
and 74,552 bytes. The final source keeps four u64 members. It reuses
the complete [oracle profile checks](../src/authority_profile.inc)
from both fee policy handlers. Both earlier programs expand to exactly
the same bytes as at a3db267.

* [Market rotation](../src/authority_market_v16.root) checks the live
  current signer, tentatively stores the new market key, rejects zero
  and compares all 32 bytes with the incoming signer. It snapshots
  five decisions against the previous signer before changing any role.
* [Asset rotation](../src/authority_asset_v16.root) checks the incoming
  signature unless burning, selects the old role by kind, and requires
  the live cold admin or that live role holder. The selected record is
  written tentatively, then the stored nonzero key must exactly match
  the co-signer before returning success.

The [shared write block](../src/authority_write.inc) targets only the
four words belonging to each selected key. A single store preserves
all unrelated bytes. A key can be partial between its four stores.
No invocation can observe that intermediate value through a CPI.
An error, including a mismatched incoming key, relies on VM rollback.
Both sources have 20 dynamic word stores each with a typed assignment.

## Evidence and limits

The [replay](../tests/check_next_tags.py) starts at public initialization
with 1, 3 or 14 configured instruments and capacities 1, 5 or 32. It
compares 116 commits and 100 rollbacks against the pinned Rust executable.
It reconstructs the expected market bytes from every successful authority
sequence independently, exercises a third signer, checks disabled and
nonburnable roles, and tests a one-bit mismatch in each 64-bit word.
It also compares a fee change authorized after rotation and an atomic
rotation reversed by a subsequent failure. The signed receipt digest is
`f1d823441d4c2a60709f7e9560d0260b64ce43cc8df8d1ee39eabe1abd15e144`.

Two additional signed transactions are deliberate differential controls,
outside those counts. When the old and new signer are the same account,
Rust accepts the tested no-op market and cold-admin rotations. Rootbit
rejects the duplicate account with `Custom(2)`. Both leave all nonpayer
accounts unchanged. An explicit alias in the current language would
require a separate layout with the same selector, width and arity.
The decode-first dispatcher cannot distinguish that layout. The replay
pins both signed messages and requires the respective outcomes. The
implemented lane assumes distinct signers and canonical public layouts.
Combined faults can have different error precedence. Other profile modes
and arbitrary malformed market snapshots lack equivalence evidence.
