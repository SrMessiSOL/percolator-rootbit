"""Replay tag 6 in mixed authenticated and manual books from empty addresses."""
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_crank as marks
import check_distress as distress
import check_positions as positions
from check_settlement import Transcript, environment, opening, source
from check_v16_integrated import link_recipe

IMAGE = "39368b2dca4a151a69ff05aa3440e102786b7413c92538e9d4b4dcd54ef64160"
RUST = "a1decb6c13c1564a8d65121f082d02669db17eeb50d2dbcf9613c5ed263c0f4d"


def recipe():
    routes, options = link_recipe(rust_transfers=True, joined=True, dynamic_market=True,
                                   multislot=True, positions=True)
    # A stale mark and an invalid stored position have different meanings
    # for error 35. Keep the ordinary position mapping on tag 6.
    selected = [(tag, text) for tag, text in routes if tag in (0, 1, 3, 9)]
    configure = source(HERE.parent / "src" / "configure_auth_mark_v16.root")
    options["handler_errors"] = {configure: {"custom.35": 19}}
    selected.extend(((62, configure), (6, source(HERE.parent / "src" / "cycle_trade_v16.root"))))
    return selected, options


def order(v, suite, label, state, asset, size, slot=0, *, reported=900_000, fee=15):
    ix = opening.trade(asset, size, fee, reported)
    after = suite.run((label, asset, size), state, [ix], [v.signer, v.peer], slot)
    expected = positions.model(state, ix)
    expected[v.PAYER] = after[v.PAYER]
    assert after == expected, (label, asset, size)
    return after


def profiles(v, suite):
    for capacity, slots, clock, managed in (
            (1, 1, 0, (0,)),
            (3, 3, 0, (0, 2)),
            (14, 14, 9, (1, 5, 11, 13)),
            (32, 14, 0, tuple(range(14)))):
        label = (capacity, clock)
        both = [v.signer, v.peer]
        initial = v.address_data(capacity)
        setup = opening.setup(slots)
        state = suite.run(("setup", label), initial, setup, both, clock, cpi=3)
        if clock:
            suite.run(("old mark", label), state, [marks.mark(62, 1_000_000, managed[0])],
                      [v.signer], clock - 1, success=False)
        for i in range(0, len(managed), 4):
            ops = [marks.mark(62, 1_000_003 + 123_489 * j, j) for j in managed[i:i+4]]
            state = suite.run(("configure", label, i), state, ops, [v.signer], clock)
        # An out-of-range reported price is still invalid. A valid print
        # cannot change fees or risk at a fixed authenticated price.
        target = managed[-1]
        for reported in (0, 10**12 + 1):
            suite.run(("price", label, reported), state, [opening.trade(target, 10, reported=reported)],
                      both, clock, success=False)
        smallest, largest = (order(v, suite, ("same", label, p), state, target, -9_000_001,
                                   clock, reported=p) for p in (1, 10**12))
        assert smallest == largest
        opened = {}
        for i in reversed(range(slots)):
            size = (-1)**i * (100_000 + 765 * i)
            state = order(v, suite, ("open", label), state, i, size, clock,
                          reported=1 if i % 2 else 10**12)
            opened[i] = size
        assert v.read(state[v.portfolio], 348) == (1 << slots) - 1
        first = slots - 1
        state = order(v, suite, ("free", label), state, first, -opened[first], clock)
        if slots > 1:
            # A resize on another book must not migrate into the free leg.
            delta = 113
            state = order(v, suite, ("raise", label), state, 0, delta, clock, fee=41)
            state = order(v, suite, ("reduce", label), state, 0, -delta, clock)
            assert positions.positions(state[v.portfolio].data)[0] is None
            state = order(v, suite, ("reverse", label), state, 0, -2 * opened[0], clock)
            assert positions.positions(state[v.portfolio].data)[0] == (0, -opened[0])
        state = order(v, suite, ("reuse", label), state, first, -opened[first], clock)
        assert v.read(state[v.peer_portfolio], 348) == (1 << slots) - 1
        suite.run(("rollback", label), state, [opening.trade(first, opened[first]),
                  opening.trade(slots, 1)], both, clock, success=False)
    # Include the deposits, marks and two opposite exposures in the same
    # signed transaction. The last invalid order must undo both fills.
    ops = opening.setup(3) + [marks.mark(62, 950_001, 0), marks.mark(62, 1_099_999, 2),
                              opening.trade(0, 2_000_000), opening.trade(2, -2_000_000)]
    initial = v.address_data(3)
    for fail in (False, True):
        group = ops + ([opening.trade(3, 1)] if fail else [])
        result = suite.run(("atomic", fail), initial, group, both, slot=0, success=not fail, cpi=3)
        if not fail:
            assert v.read(result[v.portfolio], 348) == 3


def observer(v, suite):
    for name, spec in distress.CASES.items():
        size, _, mm, im, move, fee, cap, chunk, floor = spec
        state = v.address_data(1)
        state[marks.THIRD] = state[v.portfolio]
        ops = opening.setup(1)
        msg = bytearray(v.init_message(1, 30, floor=floor, margin=mm, move=move, fee=fee, cap=cap))
        opening.put(msg, 67, im, 8)
        opening.put(msg, len(msg)-32, chunk)
        ops[0] = v.instruction(bytes(msg), [v.market], [v.mint])
        ops.append(v.instruction(b"\x01", [v.market, marks.THIRD]))
        state = suite.run(("observer", name), state, ops, [v.signer, v.peer], slot=0, cpi=3)
        assert v.read(state[v.market], 949) == 3
        state = suite.run(("mark", name), state, [marks.mark(62, 1_000_000, hint=0)],
                          [v.signer], slot=0)
        after = order(v, suite, ("before loss", name), state, 0, size)
        assert state[marks.THIRD] == after[marks.THIRD]


def guards(v, image):
    # These states lie outside the bounded profile. They are not Rust observations.
    both = [v.signer, v.peer]
    ops = opening.setup(1) + [marks.mark(62, 1_000_000)]
    fresh, err, *_ = v.execute(image, v.address_data(1), ops, both)
    assert not err
    trade = opening.trade(0, -1_000_000)
    for offset, val, width in ((209, 0, 1), (1190, 1, 1), (1191, 1, 1),
                               (1358, 999_999, 8), (1390, 1_000_001, 8),
                               (1783, 1, 16), (941, 1, 8), (949, 4, 8)):
        faulty = v.patch(fresh[v.market], offset, v.number(val, width))
        _, error, _, _, calls, _ = v.execute(image, {**fresh, v.market: faulty}, [trade], both)
        assert error == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(14))))", (offset, error)
        assert not calls
    # The tag-62 override must not leak to tag 6's stored leg validation.
    invalid = v.patch(fresh[v.portfolio], 356 + 30, bytes(8))
    _, error, _, _, calls, _ = v.execute(image, {**fresh, v.portfolio: invalid}, [trade], both)
    assert error == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(17))))", error
    assert not calls
    initial = v.address_data(1)
    initial[marks.THIRD] = initial[v.portfolio]
    ops.extend([v.instruction(b"\x01", [v.market, marks.THIRD]),
                v.instruction(b"\x03" + v.number(1_000), [v.market, marks.THIRD, v.user, v.vault],
                              [v.spl])])
    with_funds, err, *_ = v.execute(image, initial, ops, both)
    assert not err, err
    _, error, _, _, calls, _ = v.execute(image, with_funds, [trade], both)
    assert error == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(14))))", error
    assert not calls


def main(combined=None):
    v, reference_only = environment()
    marks.v = positions.v = v
    suite = Transcript(v, combined or recipe, reference_only)
    profiles(v, suite)
    observer(v, suite)
    suite.finish(RUST, reference_only)
    if not reference_only:
        if not combined:
            assert sha256(suite.image).hexdigest() == IMAGE
            for method, digest in (("run", positions.RUST_TRANSCRIPT),
                                   ("extended", positions.EXTENDED_TRANSCRIPT)):
                control = positions.Changes(suite.image, v.original)
                getattr(control, method)()
                assert control.digest.hexdigest() == digest
            print("373 historical changes and 21 extension controls preserved")
        guards(v, suite.image)
        print("10 out-of-profile rejection controls")


if __name__ == "__main__":
    main()
