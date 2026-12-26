"""Reduce the debtor's live leg before resolution and finalize the peer reset."""
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_distress as distress
from check_settlement import ERRORS, Transcript, close, environment, opening, source

RUST = "6f1724988cfce36d59e5be5fbe4ca56c3e005ea555abeafe202e759b3f72dcdc"
SCALE = 10**12
read = opening.value


def recipe():
    routes = [(tag, source(HERE.parent / "src" / f"peer_exit_{name}_v16.root"))
              for tag, name in ((44, "reduce"), (45, "reset"))]
    return routes, dict(outline=False, decode_first=True, allow_extra_accounts=False,
                        errors={**ERRORS, "custom.46": 19, "custom.47": 23, "custom.82": 22})


def reduce(v, qty, *, owner=None, asset=0):
    data = struct.pack("<BH", 44, asset) + v.number(qty)
    return v.instruction(data, [v.market, v.portfolio], signed=[owner or v.owner])


def reset(v, side, asset=0):
    return v.instruction(struct.pack("<BHB", 45, asset, side), [v.market], signed=[])


def unchanged(v, after, before):
    assert all(after[k] == before[k] for k in before if k != v.PAYER)


def check_admission(v, image, before, remaining, side):
    """Out-of-profile accounting changes are discarded before replay resumes."""
    for key, offset in ((v.portfolio, 196), (v.market, 1751 + 16*side),
                        (v.market, 1975 + 16*side), (v.market, 2657 + 97*(1-side))):
        old = before[key]
        trial = {**before, key: v.patch(old, offset, bytes([old.data[offset] ^ 1]))}
        after, err, _, _, inner, _ = v.execute(image, trial, [reduce(v, remaining)], [v.signer], 2)
        assert err and not inner
        unchanged(v, after, trial)


def exits(v, suite):
    for name, case in distress.CASES.items():
        if not (name.startswith("partial-") or name == "drain"):
            continue

        def run(label, state, ops, signers=(), slot=2, **kw):
            return suite.run((name, label), state, ops, signers, slot, **kw)

        before, steps = distress.history(v, case)
        for i, (ops, signers, slot) in enumerate(steps):
            before = run(("setup", i), before, ops, signers, slot, cpi=3 if i == 0 else 0)
        live = run("liquidate", before, [distress.crank(v)], [v.signer], slot)
        distress.verify(v, name, before, live)
        side = live[v.peer_portfolio].data[369]
        n = abs(case[0])
        q = read(live[v.portfolio].data, 442)
        assert 0 < q < n == read(live[v.peer_portfolio].data, 442)
        assert read(live[v.market].data, 1975 + 16*side) == q
        assert read(live[v.market].data, 1751 + 16*side) == q * 10**15 // n
        if suite.image != v.original:
            check_admission(v, suite.image, live, q, side)

        # Negative branch. The frozen peer is still in the same epoch.
        resolve = v.instruction(b"\x13", [v.market])
        debtor, peer = close(v), close(v, True)
        frozen = run("premature resolution", live, [resolve], [v.signer], 3)
        run("too late to rebalance", frozen, [reduce(v, q)], [v.signer], 4, success=False)
        run("peer cannot clear", frozen, [peer], slot=4, success=False)
        _, err, _, _, inner, _ = v.execute(suite.image, frozen, [peer], [], 4)
        assert err == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(25))))"
        assert not inner
        run("both roll back", frozen, [debtor, peer], slot=4, cpi=1, success=False)

        # None of the live continuations are fed a resolved or rejected output.
        run("owner", live, [reduce(v, q, owner=v.other)], [v.peer], success=False)
        run("zero", live, [reduce(v, 0)], [v.signer], success=False)
        run("unknown asset", live, [reduce(v, q, asset=1)], [v.signer], success=False)
        run("invalid side", live, [reset(v, 2)], success=False)
        run("invalid reset asset", live, [reset(v, side, 1)], success=False)
        unchanged(v, run("debtor normal", live, [reset(v, 1-side)]), live)
        unchanged(v, run("drain or normal", live, [reset(v, side)], success=name != "drain"), live)

        for amount in (1, q//2, q-1):
            less = run(("partial", amount), live, [reduce(v, amount)], [v.signer])
            left = q - amount
            assert less[v.vault] == live[v.vault]
            assert less[v.peer_portfolio] == live[v.peer_portfolio]
            assert read(less[v.market].data, 1975) == read(less[v.market].data, 1991) == left
            assert read(less[v.portfolio].data, 442) == left
            prior = q * 10**15 // n
            assert read(less[v.market].data, 1751 + 16*side) == prior * left // q

        finish = reduce(v, q)
        detached = run("drain", live, [finish], [v.signer])
        oversized = run("clamp", live, [reduce(v, 2**128-1)], [v.signer])
        assert oversized == detached
        assert detached[v.peer_portfolio] == live[v.peer_portfolio]
        assert detached[v.vault] == live[v.vault]
        assert detached[v.market].data[2199 + side] == 2
        assert read(detached[v.market].data, 2183 + 8*side, 8) == 1
        assert read(detached[v.market].data, 941, 8) == 1
        assert read(detached[v.portfolio].data, 348, 8) == 0
        assert read(detached[v.market].data, 1975) == read(detached[v.market].data, 1991) == 0
        run("already detached", detached, [finish], [v.signer], success=False)
        finalizer = reset(v, side)
        run("peer still present", detached, [finalizer], success=False)
        ready = run("resolve", detached, [resolve], [v.signer], 3)
        run("frozen peer still present", ready, [finalizer], slot=4, success=False)

        product = n * abs(case[1][-1] - 1_000_000)
        gain, rem = divmod(product, 1_000_000)
        dust = int(rem != 0)
        assert read(ready[v.portfolio].data, 196) == gain + dust
        assert read(ready[v.market].data, 893) == (gain + dust) * SCALE
        finals = []
        for reverse in (False, True):
            current = ready
            for second in (reverse, not reverse):
                op = peer if second else debtor
                paid = run(("paid", reverse, second), current, [op], slot=4, cpi=1)
                portfolio, dest = (v.peer_portfolio, v.peer_user) if second else (v.portfolio, v.user)
                amount = read(current[portfolio].data, 148) + (gain if second else 0)
                assert v.read(paid[dest], 64) - v.read(current[dest], 64) == amount
                assert v.read(current[v.vault], 64) - v.read(paid[v.vault], 64) == amount
                current = run(("replay", reverse, second), paid, [op], slot=5)
                unchanged(v, current, paid)
            finals.append(current)
        assert finals[0] == finals[1]
        paid = finals[0]
        assert read(paid[v.market].data, 941, 8) == read(paid[v.market].data, 781) == 0
        assert read(paid[v.market].data, 893) == dust * SCALE
        assert v.read(paid[v.vault], 64) == read(paid[v.market].data, 765) + dust
        done = run("finalize", paid, [finalizer], slot=6)
        risk = v.read(paid[v.market], 981)
        expected = v.patch(paid[v.market], 981, v.number(risk + 1, 8))
        expected = v.patch(expected, 2199 + side, b"\0")
        unchanged(v, done, {**paid, v.market: expected})
        unchanged(v, run("repeat reset", done, [finalizer], slot=7), done)
        atomic = [finish, resolve, debtor, peer, finalizer]
        combined = run("atomic", live, atomic, [v.signer], 3, cpi=2)
        unchanged(v, combined, done)
        bad = run("rollback", live, [*atomic, reset(v, 2)], [v.signer], 3, cpi=2, success=False)
        unchanged(v, bad, live)


def main():
    v, reference_only = environment()
    if reference_only:
        combined = recipe
    else:
        from check_economic import recipe as combined
    suite = Transcript(v, combined, reference_only)
    exits(v, suite)
    suite.finish(RUST, reference_only)


if __name__ == "__main__":
    main()
