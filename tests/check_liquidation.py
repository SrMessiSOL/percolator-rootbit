"""Full liquidation selected by a live crank after a refreshed V16 oracle loss."""
from base64 import b64decode, b64encode
import json
from pathlib import Path
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_settlement import ERRORS, Transcript, environment, opening, source

STATES = HERE / "liquidation_states.json"
RUST_TRANSCRIPT = "e68327aedb048c391f11d2c20acb3fec0295b450f731a6983370f0f46532d9a9"


def recipe():
    routes = [(5, source(HERE.parent / "src" / "liquidate_v16.root"))]
    return routes, dict(outline=True, decode_first=True, allow_extra_accounts=True,
                        errors={**ERRORS, "custom.43": 19, "custom.45": 22})


def cases():
    for side in (-1, 1):
        for fee, cap in ((0, 0), (25, 10**9), (25, 77777)):
            yield side, fee, cap


def crank(v, observed=False):
    hint = b"\x01\x00\x00\x00" if observed else b"\x00"
    return v.instruction(b"\x05" + v.number(1, 8) + hint, [v.market, v.portfolio])


def refresh(v, side, fee, cap):
    def mark(tag, slot, price):
        return v.instruction(bytes([tag]) + v.number(0, 2) + v.number(slot, 8)
                             + v.number(price, 8), [v.market])

    # Every input is reached by executing instructions on the pinned Rust
    # program. No edits to account bytes or synthetic health certificates.
    ops = opening.setup(1)
    msg = v.init_message(1, 30, floor=375_000_000, move=6000, fee=fee, cap=cap)
    ops[0] = v.instruction(msg, [v.market], [v.mint])
    state = v.address_data(1)
    price = 1_000_000 - side * 500_000
    for instructions, signers, slot in (
            (ops, [v.signer, v.peer], 0),
            ([mark(62, 0, 1_000_000)], [v.signer], 0),
            ([opening.trade(0, side * 250_000_000)], [v.signer, v.peer], 0),
            ([mark(63, 1, price)], [v.signer], 1),
            ([crank(v, observed=True)], [v.signer], 1)):
        state, err, *_ = v.execute(v.original, state, instructions, signers, slot)
        assert err is None, (side, fee, cap, err)
    return state


def serialize(state):
    # A single compressed row preserves the complete account vector and order.
    data = [bytes(a).hex() for a in state.values()]
    return b64encode(zlib.compress(json.dumps(data).encode(), 9)).decode()


def restore(v, row):
    data = json.loads(zlib.decompress(b64decode(row, validate=True)))
    return {k: v.Account.from_bytes(bytes.fromhex(a))
            for k, a in zip(v.address_data(1), data, strict=True)}


def verify(v, before, after, side, fee, cap):
    value = opening.value
    old, new = (s[v.market].data for s in (before, after))
    a, b = (s[v.portfolio].data for s in (before, after))
    assert value(a, 196) == 125_000_000
    assert value(old, 749) == value(old, 781) + value(old, 765) + value(a, 196)
    assert value(a, 196) == value(b, 196)
    assert value(a, 148) == 500_000_000 - 750_000 - 125_000_000
    assert value(a, 8980) == 750_000
    notional = 250_000_000 * (1_000_000 - side * 500_000) // 1_000_000
    paid = min(cap, (notional * fee + 9999) // 10000)
    assert value(a, 148) - value(b, 148) == paid == value(old, 781) - value(new, 781)
    assert value(new, 765) - value(old, 765) == paid == value(new, 925) - value(old, 925)
    assert value(old, 749) == value(new, 749) == v.read(after[v.vault], 64)
    assert value(new, 781) == value(b, 148) + value(after[v.peer_portfolio].data, 148)
    assert value(new, 749) == value(new, 781) + value(new, 765) + value(b, 196)
    assert value(new, 1190 + 1011) + value(new, 1190 + 1027) == value(new, 925)
    assert after[v.peer_portfolio] == before[v.peer_portfolio]
    assert value(new, 941, 8) == 1
    assert value(b, 348, 8) == value(b, 8980) == value(b, 9044, 8) == 0
    assert value(b, 8932) == value(b, 148) and b[9052] == 1
    assert value(new, 1190 + 785) == value(new, 1190 + 801) == 0
    assert value(new, 1190 + 817, 8) == int(side == -1)
    assert value(new, 1190 + 825, 8) == int(side == 1)
    assert new[1190 + (1009 if side == -1 else 1010)] == 2


def main():
    v, reference_only = environment()
    suite = Transcript(v, recipe, reference_only)
    rows = json.loads(STATES.read_text())
    for key, row in zip(cases(), rows, strict=True):
        state = restore(v, row)
        if v.original:
            assert refresh(v, *key) == state
        ix = crank(v)
        if not reference_only:
            # This subset guard is stronger than the general Rust contract.
            # Never include these model-only controls in the Rust transcript.
            for delta in (-1, 1):
                bad = state.copy()
                p = state[v.portfolio]
                bad[v.portfolio] = v.patch(p, 196, v.number(opening.value(p.data, 196) + delta))
                _, err, _, _, inner, _ = v.execute(suite.image, bad, [ix], [v.signer], 1)
                assert err == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(14))))"
                assert not inner
        after = suite.run(("liquidate", key), state, [ix], [v.signer], slot=1)
        verify(v, state, after, *key)
        # The caller may differ from the portfolio owner. It earns no reward.
        third = v.instruction(ix.data, [v.market, v.portfolio], signed=[v.other])
        other = suite.run(("permissionless", key), state, [third], [v.peer], slot=1)
        assert other == after
        readonly = v.Instruction(v.program, ix.data, [ix.accounts[0], ix.accounts[1],
                                                     v.Meta(v.portfolio, False, False)])
        suite.run(("readonly", key), state, [readonly], [v.signer], slot=1, success=False)
        invalid = v.instruction(b"\xff", [v.market, v.portfolio])
        suite.run(("atomic", key), state, [ix, invalid], [v.signer], slot=1, success=False)
    suite.finish(RUST_TRANSCRIPT, reference_only)
    if not reference_only:
        print("12 additional custody guard rollbacks outside the Rust transcript")


if __name__ == "__main__":
    main()
