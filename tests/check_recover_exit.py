"""Force a paired exit at the frozen mark and resolve only while V16 is live."""
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_cycle_recovery as recovery
import check_distress as distress
from check_settlement import Transcript, close, environment, opening, source

RUST = "2373b2af2485dfbc0a13d03d54be4e8b4f0c4eea3d499f9bc2e8c5a6b8510770"


def recipe():
    _, options = recovery.recipe()
    options["errors"].update({"signer.closer": 6, "alias.b.a": 9,
                              "owner.a": "IncorrectProgramId", "owner.b": "IncorrectProgramId",
                              "mut.a": 7, "mut.b": 7, "size.a": 5, "size.b": 5})
    routes = [(tag, source(HERE.parent / "src" / f"recover_exit_{name}_v16.root"))
              for tag, name in ((39, "stale"), (64, "force"))]
    return routes, options


def stale(v, hint=0):
    return v.instruction(struct.pack("<BQ", 39, hint), [v.market], signed=[])


def force(v, asset, amount, *, hint=0, swap=False):
    # The only transaction signer is the fee payer, distinct from both owners.
    a, b = v.portfolio, v.peer_portfolio
    if swap:
        a, b = b, a
    return v.instruction(struct.pack("<BHQ", 64, asset, hint) + v.number(amount),
                         [v.market, a, b], signed=[v.PAYER])


# The two receipts in each row are different by design. Check both against
# frozen evidence without adding either to the strict equality count.
MISMATCHES = {
    "reductions": ("90effc3ee6f3e3329df8c63c17f826d9d295f849eb84ef015fbfe25cae199b4e",
                   "0476c476f83d53c160ed45536724e0234dfff119e71d9afdd42a1805dd3661f8",
                   "49175c9cffe77a362563aa0bf3ee8fe0352d9121f4b0fe85268e3c4ae48367a7"),
    "payouts": ("1a18d4ef032cdfc7326bb492658ea679b3b136830ac6c2d6f3cb53f1ead1fb2e",
                "2a013a078ec9d2854bec2cb4ce605071c550cfd1b01f2d123cd204297181abd0",
                "c6f07222a8e79e4c2d89c4f80a486f81fe560050dc838d9851db1dc157b192e4"),
}


def meter_control(v, suite, name, state, ops, slot, *, split=None):
    def hashes(accounts):
        return [(str(k), sha256(bytes(a)).hexdigest()) for k, a in accounts.items()]

    message, reference, candidate = MISMATCHES[name]
    assert candidate != reference
    for image, expected in ((v.original, reference), (suite.image, candidate)):
        if image is None or (expected == candidate and image == v.original):
            continue
        after, err, wire, fee, inner, units = v.execute(image, state, ops, [], slot)
        assert sha256(wire).hexdigest() == message and fee == 5_000
        frame = [hashes(state), wire.hex(), fee, err, hashes(after),
                 [(i.program_id_index, bytes(i.accounts).hex(), bytes(i.data).hex()) for i in inner]]
        assert sha256(json.dumps(frame, separators=(",", ":")).encode()).hexdigest() == expected
        if expected == reference:
            assert err == "TransactionErrorInstructionError((2, Fieldless(ProgramFailedToComplete)))"
            assert units == v.LIMIT == 1_400_000
            assert len(inner) == int(split is not None)
        elif split is None:
            assert err == "TransactionErrorInstructionError((3, Tagged(InstructionErrorCustom(18))))"
            assert not inner
        else:
            assert err is None and len(inner) == 2
            assert all(after[k] == split[k] for k in state if k != v.PAYER)
        print("Known mismatch", name, "Rust" if expected == reference else "Rootbit", err, units)


def check_reduction(v, before, after, assets, selected, amount):
    value = opening.value
    slot = assets.index(selected)
    base = 1190 + 1797 * selected
    old, new = before[v.market].data, after[v.market].data
    initial = value(old, base + 785)
    assert initial > 0
    remaining = max(0, initial - amount)
    assert after[v.vault] == before[v.vault]
    assert new[:941] == old[:941]
    assert new[949:base + 785] == old[949:base + 785]
    assert new[base + 897:] == old[base + 897:]
    assert v.read(before[v.market], 941) - v.read(after[v.market], 941) == 2 * int(not remaining)
    for offset in (785, 801, 865, 881):
        assert value(new, base + offset) == remaining
    for offset in (817, 825):
        assert value(new, base + offset, 8) == int(bool(remaining))
    for key in (v.portfolio, v.peer_portfolio):
        p, q = before[key].data, after[key].data
        assert p[:348] == q[:348]
        assert value(p, 348, 8) ^ value(q, 348, 8) == (0 if remaining else 1 << slot)
        leg = 356 + 144 * slot
        assert q[356:leg] == p[356:leg]
        assert q[leg + 144:8932] == p[leg + 144:8932]
        assert value(q, leg + 86) == remaining
        assert int.from_bytes(q[leg + 14:leg + 30], "little", signed=True) == (
            remaining if p[leg + 13] == 0 else -remaining)
        assert value(q, 9028, 8) == value(q, 9036, 8) == 1
        assert value(q, 9044, 8) == value(q, 348, 8)
        assert q[9052] == 1
        # These manual markets have unit marks, so the change in worst
        # notional is exactly the reduction in matched exposure.
        assert value(p, 8996) - value(q, 8996) == initial - remaining


def local_guards(v, image, frozen, selected, instruction):
    # These deliberately inconsistent copies must never enter a live path.
    for key, offset in (
            (v.market, 1190 + selected * 1797 + 785),  # only one side's open interest
            (v.market, 1190 + 1011),                   # a neighboring insurance budget
            (v.portfolio, 9028),                       # one certificate epoch
            (v.peer_portfolio, 356 + 144 + 86)):       # a leg's weight
        saved = frozen[key]
        modified = v.patch(saved, offset, bytes([saved.data[offset] ^ 1]))
        state = {**frozen, key: modified}
        _, err, _, _, inner, _ = v.execute(image, state, [instruction], [], 4)
        assert err == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(14))))"
        assert not inner


def forced(v, suite):
    for count, capacity, assets, selected in (
            (1, 1, (0,), 0), (3, 5, (2, 1, 0), 1), (14, 32, (4, 7, 13), 13),
            (14, 14, tuple(reversed(range(14))), 0)):

        def run(label, state, ops, slot, signers=(), *, ok=True, cpi=0):
            return suite.run(("forced", capacity, label), state, ops, signers, slot, success=ok, cpi=cpi)

        pair = [v.signer, v.peer]
        state = run("open", v.address_data(capacity), opening.setup(count), 0, pair, cpi=3)
        for i, index in enumerate(assets):
            size = (100_000 + 51 * i) * (-1 if index % 2 else 1)
            state = run(("trade", index), state, [opening.trade(index, size)], 0, pair)
        run("unconfigured", state, [stale(v, 2**64-1)], 1, ok=False)
        enabled = run("policy", state, [recovery.policy(v)], 0, [v.signer])
        first = force(v, selected, 51_239, hint=2**64-1)
        run("not shut down", enabled, [first], 5, ok=False)
        frozen = run("shutdown", enabled, [recovery.shutdown(v, selected)], 1, [v.signer])
        if capacity == 5 and suite.image != v.original:
            local_guards(v, suite.image, frozen, selected, first)
        threshold = v.read(frozen[v.market], 168) + 1_000
        assert threshold == 1_000 + int(selected == 0)
        run("zero", frozen, [force(v, selected, 0)], 4, ok=False)
        run("absent", frozen, [force(v, count, 1)], 4, ok=False)
        run("early", frozen, [first], 3, ok=False)
        run("mature", frozen, [first], threshold, ok=False)
        unsigned = v.Instruction(v.program, first.data, [v.Meta(v.other, False, False), *first.accounts[1:]])
        run("missing signature", frozen, [unsigned], 4, ok=False)
        run("duplicate", frozen, [v.instruction(first.data, [v.market, v.portfolio, v.portfolio],
                                                 signed=[v.PAYER])], 4, ok=False)
        partial = run("partial", frozen, [first], 4)
        check_reduction(v, frozen, partial, assets, selected, 51_239)
        finish = force(v, selected, 2**128 - 1, swap=True)
        complete = run("complete", partial, [finish], 5)
        check_reduction(v, partial, complete, assets, selected, 2**128 - 1)
        capped = run("capped", frozen, [finish], threshold-1)
        assert all(capped[k] == complete[k] for k in capped if k != v.PAYER)
        run("repeat", complete, [finish], 6, ok=False)
        if len(assets) == 14:
            meter_control(v, suite, "reductions", frozen, [first, finish, finish], 5)
            run("premature atomic", frozen, [first, stale(v)], 5, ok=False)
        else:
            run("atomic rollback", frozen, [first, finish, finish], 5, ok=False)
        run("premature resolve", complete, [stale(v, 2**64 - 1)], threshold-1, ok=False)
        ready = run("stale", complete, [stale(v)], threshold)
        expected = bytearray(complete[v.market].data)
        expected[1058] = 1
        for at in (1045, 1059):
            opening.put(expected, at, threshold, 8)
        assert ready[v.market].data == expected
        run("resolved", ready, [stale(v)], threshold+1, ok=False)
        run("force after resolve", ready, [first], threshold+1, ok=False)
        both = [close(v), close(v, True)]
        run("unsigned early", ready, both, threshold+2, ok=False)
        if len(assets) == 14:
            # The original reports a generic failure at the signed limit
            # when closing both thirteen-leg portfolios together.
            run("late rollback", ready, [both[0], stale(v)], threshold+3, ok=False, cpi=1)
            paid = run("first", ready, [both[0]], threshold+3, cpi=1)
            paid = run("second", paid, [both[1]], threshold+3, cpi=1)
            meter_control(v, suite, "payouts", ready, both, threshold+3, split=paid)
        else:
            run("late rollback", ready, [*both, stale(v)], threshold+3, ok=False, cpi=2)
            paid = run("settle", ready, both, threshold+3, cpi=2)
        assert v.read(paid[v.market], 941) == 0
        assert v.read(paid[v.vault], 64) == opening.value(paid[v.market].data, 765)
        for owner, dest in ((v.portfolio, v.user), (v.peer_portfolio, v.peer_user)):
            assert v.read(paid[dest], 64) - v.read(ready[dest], 64) == opening.value(ready[owner].data, 148)
            assert v.read(paid[owner], 348) == 0


def blocked(v, suite):
    # A pending debt and a declared market recovery are different states.
    for name, chunk in (("capacity", 129_949_999), ("capacity", 80_000_000), ("booked-long", 500_000)):
        spec = list(distress.CASES[name])
        spec[7] = chunk

        def run(label, state, ops, slot, signers=(), *, ok=True, cpi=0):
            return suite.run(("barrier", chunk, label), state, ops, signers, slot, success=ok, cpi=cpi)

        state, steps = distress.history(v, spec)
        for index, (ops, signers, slot) in enumerate(steps):
            state = run(index, state, ops, slot, signers, cpi=3 if index == 0 else 0)
        state = run("policy", state, [recovery.policy(v)], slot, [v.signer])
        state = run("shutdown", state, [recovery.shutdown(v, 0)], slot, [v.signer])
        pending = run("loss", state, [recovery.forfeit(v, 0)], slot, [v.signer])
        assert pending[v.market].data[1058] == 0
        assert opening.value(pending[v.portfolio].data, 9225) > 0
        mature = slot + 1_000
        resolved = run("before declaration", pending, [stale(v)], mature)
        assert resolved[v.market].data[1058] == 1
        assert resolved[v.portfolio] == pending[v.portfolio]
        assert resolved[v.vault] == pending[v.vault]
        # Take the other continuation from the same publicly reached ledger.
        expired = run("declare", pending, [distress.crank(v)], slot+2, [v.signer])
        assert expired[v.market].data[1056:1059] == bytes([1, 4, 2])
        run("stale after declaration", expired, [stale(v, mature)], mature, ok=False)
        run("force after declaration", expired, [force(v, 0, 1)], mature, ok=False)
        run("admin after declaration", expired, [v.instruction(b"\x13", [v.market])],
            mature, [v.signer], ok=False)
        run("payout after declaration", expired, [close(v, True, signed=True)], mature, [v.peer], ok=False)


def exits(v, suite):
    opening.v = recovery.marks.v = v
    forced(v, suite)
    blocked(v, suite)


def main(combined=None):
    v, reference_only = environment()
    if combined is None and not reference_only:
        from check_economic import recipe as combined
    suite = Transcript(v, combined or recipe, reference_only)
    exits(v, suite)
    suite.finish(RUST, reference_only)
    if reference_only:
        assert suite.digest.hexdigest() == RUST


if __name__ == "__main__":
    main()
