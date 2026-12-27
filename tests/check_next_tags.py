"""Market rotation, delegated authority isolation and irreversible cold-admin burn in LiteSVM."""
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_settlement import ERRORS, Transcript, environment, opening, source

RUST = "f1d823441d4c2a60709f7e9560d0260b64ce43cc8df8d1ee39eabe1abd15e144"
ZERO = bytes(32)
OFFSETS = (368, 24, 56, 88, 120)
# Same-role messages have different outcomes. Keep them out of the match count.
SAME_KEY = {
    32: "f49e61b2dd6f8cd71bfd0977fb8e11566dad692e0a97c5b08c561f97c25976df",
    65: "ed0ccf2b6a443f76eab59750222706b0e783ad3d9a49c5c354fcedd8e99b3901",
}


def recipe():
    routes = [(tag, source(HERE.parent / "src" / f"authority_{kind}_v16.root"))
              for tag, kind in ((32, "market"), (65, "asset"))]
    return routes, dict(outline=True, decode_first=True, errors={**ERRORS, "custom.44": 6})


def histories(v, suite):
    def rotation(tag, current=v.owner, incoming=v.other, *, asset=0, kind=0,
                 wire=None, signed=True, cosigned=True):
        data = bytes([tag])
        if tag == 65:
            data += v.number(asset, 2) + bytes([kind])
        return v.Instruction(v.program, data + (bytes(incoming) if wire is None else wire),
                             [v.Meta(current, signed, False), v.Meta(incoming, cosigned, False),
                              v.Meta(v.market, False, True)])

    def fee(who):
        return v.instruction(b"\x37" + v.number(27, 8), [v.market], signed=[who])

    def expected(before, ops):
        # Interpret only successful authority instructions. Compute all five
        # offsets from the public profile layout and inspect the old key before
        # each market migration. There must be no change outside that image.
        data = bytearray(before[v.market].data)
        for ix in ops:
            key = bytes(ix.accounts[1].pubkey)
            if ix.data[0] == 32:
                old = data[16:48]
                assert old == bytes(ix.accounts[0].pubkey)
                data[16:48] = key
                for offset in OFFSETS:
                    start = 1190 + offset
                    if data[start:start + 32] == old:
                        data[start:start + 32] = key
            else:
                assert ix.data[0] == 65
                asset = int.from_bytes(ix.data[1:3], "little")
                start = 1190 + asset * 1797 + OFFSETS[ix.data[3]]
                data[start:start + 32] = ZERO if ix.data[4:] == ZERO else key
        return v.patch(before[v.market], 0, bytes(data))

    for slots, capacity in ((1, 1), (3, 5), (14, 32)):
        def run(label, before, ops, *, ok=True, calls=0):
            signers = {m.pubkey for ix in ops for m in ix.accounts if m.is_signer}
            keys = [p for p in (v.signer, v.peer) if p.pubkey() in signers]
            result = suite.run(("authorities", slots, label), before, ops, keys, 0, success=ok, cpi=calls)
            if ok and all(ix.data[0] in (32, 65) for ix in ops):
                assert result[v.market] == expected(before, ops)
                assert all(result[k] == before[k] for k in before if k not in (v.market, v.PAYER))
            return result

        fresh = run("setup", v.address_data(capacity), opening.setup(slots), calls=3)
        if slots == 1:
            for tag, digest in SAME_KEY.items():
                op = rotation(tag, incoming=v.owner)
                for image in (v.original, suite.image) if suite.compare else (suite.image,):
                    out, err, wire, cost, inner, _ = v.execute(image, fresh, [op], [v.signer], 0)
                    assert sha256(wire).hexdigest() == digest and cost == 10_000 and not inner
                    assert all(out[k] == fresh[k] for k in fresh if k != v.PAYER)
                    if image == v.original:
                        assert err is None
                    else:
                        assert err == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(2))))"
            print("Separate same-key authority controls", sorted(SAME_KEY), flush=True)
        for tag in (32, 65):
            for i, rejected in enumerate((
                    rotation(tag, signed=False), rotation(tag, cosigned=False),
                    rotation(tag, current=v.other, incoming=v.PAYER),
                    rotation(tag, kind=1, wire=ZERO, cosigned=False))):
                run(("reject", tag, i), fresh, [rejected], ok=False)
            for word in range(4):
                bad = bytearray(bytes(v.other))
                bad[8 * word + 7] ^= 128
                run(("bad key", tag, word), fresh, [rotation(tag, wire=bytes(bad))], ok=False)

        run("invalid role", fresh, [rotation(65, kind=5)], ok=False)
        run("inactive", fresh, [rotation(65, asset=slots)], ok=False)
        moved = run("market", fresh, [rotation(32)])
        run("old admin", moved, [fee(v.owner)], ok=False)
        run("new admin", moved, [fee(v.other)])
        run("rollback", fresh, [rotation(32), fee(v.owner)], ok=False)
        run("rotate and use", fresh, [rotation(32), fee(v.other)])
        restored = run("restore", moved, [rotation(32, v.other, v.owner)])
        assert restored[v.market] == fresh[v.market]

        # A delegate unrelated to the new market admin must survive
        # market rotation. Check the reverse direction for every role.
        for kind in range(5):
            give = rotation(65, incoming=v.PAYER, kind=kind)
            delegated = run(("delegate", kind), fresh, [give])
            run(("preserve", kind), delegated, [rotation(32)])
            run(("atomic", kind), fresh, [give, rotation(32)])
            run(("self rotate", kind), delegated, [rotation(65, v.PAYER, kind=kind)])
            if kind:
                run(("admin override", kind), delegated, [rotation(65, kind=kind)])
                run(("independent", kind), delegated, [rotation(65, v.PAYER, kind=kind % 4 + 1)], ok=False)
            if slots > 1:
                run(("isolation", kind), delegated, [rotation(65, v.PAYER, asset=slots-1, kind=kind)], ok=False)
                last = run(("last", kind), fresh, [rotation(65, asset=slots-1, kind=kind)])
                run(("scope", kind), last, [rotation(32)])

        burn = rotation(65, wire=ZERO, cosigned=False)
        disabled = run("burn", fresh, [burn])
        run("burn persists", disabled, [rotation(32)])
        run("no revival", disabled, [rotation(65)], ok=False)
        run("holder after burn", disabled, [rotation(65, kind=1)])
        run("undo burn", fresh, [burn, rotation(65)], ok=False)
        for kind in range(1, 5):
            run(("nonburnable", kind), fresh, [rotation(65, kind=kind, wire=ZERO, cosigned=False)], ok=False)


def main():
    from check_economic import recipe as integrated
    v, reference_only = environment()
    suite = Transcript(v, integrated, reference_only)
    histories(v, suite)
    suite.finish(RUST, reference_only)


if __name__ == "__main__":
    main()
