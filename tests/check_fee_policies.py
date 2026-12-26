"""Reconcile every changed byte of V16 fee policy updates with a separate model."""
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_settlement import ERRORS, Transcript, environment, opening, source

RUST = "73c4641076ed13bd222addf713ce3878d79d444458ec740fc8dc93e6aa39aaba"


def recipe():
    routes = [(tag, source(HERE.parent / "src" / f"fee_{name}_v16.root"))
              for tag, name in ((51, "backing"), (55, "base"))]
    return routes, dict(outline=True, decode_first=True, errors=dict(ERRORS))


def policies(v, suite):
    both = [v.signer, v.peer]
    for slots, capacity in ((1, 1), (3, 5), (14, 32)):
        def base(rate, key=v.owner):
            return v.instruction(struct.pack("<BQ", 55, rate), [v.market], signed=[key])

        def backing(domain, rate, share, key=v.owner):
            msg = struct.pack("<BHHH", 51, domain, rate, share)
            return v.instruction(msg, [v.market], signed=[key])

        def run(label, before, ops, signers=(v.signer,), ok=True, calls=0):
            return suite.run((slots, label), before, ops, list(signers), slot=0, success=ok, cpi=calls)

        state = run("prepare", v.address_data(capacity), opening.setup(slots), both, calls=3)
        # Capture a full local projection. Only the fee fields and the
        # count derived from the model can change after a successful update.
        expected = bytearray(state[v.market].data)
        rates = {}
        last = slots * 2 - 1

        def check(before, after):
            assert after[v.market] == v.patch(before[v.market], 0, bytes(expected))
            assert all(after[k] == before[k] for k in before if k not in (v.market, v.PAYER))

        def change(domain, rate, share):
            asset, side = divmod(domain, 2)
            rates[domain] = rate
            start = 1190 + 1797 * asset
            struct.pack_into("<H", expected, start + 10 + side * 2, rate)
            struct.pack_into("<H", expected, start + 14 + side * 2, share)
            if asset == 0:
                struct.pack_into("<H", expected, 206 if side else 198, rate)
                struct.pack_into("<H", expected, 442 + side * 2, share)
            struct.pack_into("<H", expected, 440, sum(bool(q) for q in rates.values()))

        for i, (domain, rate, share) in enumerate(((0, 12, 10_000), (last, 7, 999),
                                                   (0, 12, 10_000), (last, 17, 0),
                                                   (1, 10_000, 555), (0, 0, 0),
                                                   (1, 0, 0), (last, 0, 0))):
            after = run(("policy", i), state, [backing(domain, rate, share)])
            change(domain, rate, share)
            check(state, after)
            state = after
        for index, ix in enumerate((backing(last, 0, 1), backing(last, 1, 10_001),
                                    backing(last, 10_001, 0), backing(last + 1, 1, 0),
                                    backing(65535, 2, 1), base(10_001), base(2**64 - 1))):
            run(("invalid", index), state, [ix], ok=False)
        for i, ix in enumerate((backing(last, 1, 0, v.other), base(1, v.other))):
            run(("wrong", i), state, [ix], [v.peer], ok=False)
            unsigned = v.Instruction(v.program, ix.data,
                                     [v.Meta(v.owner, False, False), v.Meta(v.market, False, True)])
            run(("missing", i), state, [unsigned], [], ok=False)
        run("late", state, [base(11), backing(last, 1, 0), backing(0, 0, 1)], ok=False)
        for rate in (10_000, 0, 41):
            after = run(("base", rate), state, [base(rate)])
            struct.pack_into("<Q", expected, 144, rate)
            check(state, after)
            state = after
        trade = opening.trade(slots - 1, 1_000_000, 15)
        traded = run("fee floor", state, [trade], both)
        assert v.read(traded[v.market], 765) - v.read(state[v.market], 765) == 8200
        # The base fee and the selected backing policy must use the
        # instrument insurer, even if initial roles often have equal keys.
        if suite.image != v.original:
            for index, ix in ((0, base(12)), (slots - 1, backing(last, 1, 0))):
                off = 1190 + 1797 * index + 24
                edited = {**state, v.market: v.patch(state[v.market], off, bytes(v.other))}
                got = v.execute(suite.image, edited, [ix], [v.signer], 0)
                assert got[1] and not got[4]
                if suite.compare:
                    assert got[:-1] == v.execute(v.original, edited, [ix], [v.signer], 0)[:-1]
                for field, damage in ((12, struct.pack("<H", 10_001)), (14, b"\x01"),
                                      (18, b"\x01"), (224, b"\x01")):
                    malformed = v.patch(state[v.market], off - 24 + field, damage)
                    trial = {**state, v.market: malformed}
                    got = v.execute(suite.image, trial, [ix], [v.signer], 0)
                    assert got[1] == "TransactionErrorInstructionError((1, Fieldless(InvalidAccountData)))"
                    if suite.compare:
                        assert got[:-1] == v.execute(v.original, trial, [ix], [v.signer], 0)[:-1]
            for off, value, failure in ((440, b"\xff\xff", "Tagged(InstructionErrorCustom(15))"),
                                        (1058, b"\x03", "Fieldless(InvalidAccountData)"),
                                        (1200, b"\x01\x00", None)):
                # Model-only controls. Do not mix edited snapshots with
                # the histories from initialized accounts.
                edited = {**state, v.market: v.patch(state[v.market], off, value)}
                ix = backing(0, 2, 0)
                got = v.execute(suite.image, edited, [ix], [v.signer], 0)
                if suite.compare:
                    assert got[:-1] == v.execute(v.original, edited, [ix], [v.signer], 0)[:-1]
                if failure:
                    assert got[1] == f"TransactionErrorInstructionError((1, {failure}))"
                else:
                    assert got[1] is None
                    change(0, 2, 0)
                    check(edited, got[0])


if __name__ == "__main__":
    v, reference_only = environment()
    from check_economic import recipe as combined
    suite = Transcript(v, combined, reference_only)
    policies(v, suite)
    suite.finish(RUST, reference_only)
