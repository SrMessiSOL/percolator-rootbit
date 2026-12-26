# Fees on a selected asset and side

Before changing fees, verify the insurance authority of the selected
asset. Base trading fees use the first asset. A domain fee change must
affect only its side and adjust the enabled policy count on zero
crossings. Mirror asset zero in the wrapper. Reject a missing signature,
a fee over the engine limit or a share without a fee. If a later
instruction fails, neither a prior fee nor its counter may survive.
Reconcile the first trade after disabling backing fees with Rust.

## Results and limits

[The policy replay](../tests/check_fee_policies.py) initializes markets
with 1, 3 and 14 active instruments in 1, 5 and 32 allocated slots.
It compares every market byte to a separate offset model and checks
that wallet, vault and portfolio balances are preserved except for
transaction fees. The 75 signed receipts contain 39 commits and 36
rollbacks. After clearing the backing policies the 41 bps base floor
wins over a 15 bps request on each side of a trade for 1,000,000 units.
The insurance increase is 8,200 units.

Tag 51 requires a live market. Tag 55 uses the insurer on asset zero.
Asset zero's earlier rate is read from the wrapper before mirroring a
new policy in the book. Other slots use the profile directly.
Additional controls outside the transcript check counter overflow,
invalid mode, mismatched copies, wrong insurance authority and malformed
oracle profiles. These controls discard each changed fixture.

Charging nonzero backing fees while trading remains outside this profile.
The trade handler requires the backing policy count to have returned to
zero. Run `python -I tests/check_fee_policies.py build` with the
[pinned environment](ECONOMIC_CYCLE.md#reproduce) for live comparison.
