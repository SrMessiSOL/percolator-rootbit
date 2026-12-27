"""Compare four-account UpdateBaseUnitMints on fresh, empty and funded markets."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_settlement import ERRORS, Transcript, environment, opening, source

RUST = "f0791df93bc8094b79f197b485b53da03636b7106fa3da06ed29ef46a9baff2e"


def recipe():
    body = source(HERE.parent / "src" / "secondary_mint_v16.root")
    errors = {**ERRORS, "owner.primary_mint": 10, "owner.secondary_mint": 10,
              "custom.70": "InvalidArgument", "custom.71": "NotEnoughAccountKeys"}
    return [(60, body)], dict(decode_first=True, errors=errors)


def histories(v, suite):
    secondary, alternate = (type(v.mint).from_bytes(bytes([i]) * 32) for i in (201, 202))

    def change(primary=v.mint, second=secondary, *, first_wire=None, second_wire=None,
               signer=v.owner, signed=True, writable=True):
        msg = b"\x3c" + bytes(first_wire or primary) + bytes(second_wire or second)
        return v.Instruction(v.program, msg, [v.Meta(signer, signed, False), v.Meta(v.market, False, writable),
                                              v.Meta(primary, False, False), v.Meta(second, False, False)])

    for slots, capacity in ((1, 1), (3, 5), (14, 32)):
        genesis = v.address_data(capacity)
        mint = genesis[v.mint]
        genesis[secondary] = mint
        genesis[alternate] = mint
        setup = opening.setup(slots)
        empty_ops = setup[:1]
        install = change()

        def run(label, state, ops, signers=(v.signer,), *, ok=True, cpi=0):
            return suite.run(("secondary mint", slots, label), state, ops, list(signers), 0,
                             success=ok, cpi=cpi)

        def compare(before, after):
            expected = v.patch(before[v.market], 80, bytes(secondary))
            assert after[v.market] == expected
            assert all(before[k] == after[k] for k in before if k not in (v.market, v.PAYER))

        empty = run("initialize", genesis, empty_ops)
        assert empty[v.market].data[80:112] == bytes(32)
        installed = run("install", empty, [install])
        compare(empty, installed)
        repeated = run("repeat", installed, [install])
        compare(installed, repeated)
        atomic = run("atomic", genesis, [*empty_ops, install])
        compare(empty, atomic)
        run("old secondary required", installed, [change(second=alternate)], ok=False)
        run("old primary required", empty, [change(primary=alternate)], ok=False)
        run("late failure", empty, [install, change(second=alternate)], ok=False)
        run("wrong authority", empty, [change(signer=v.other)], [v.peer], ok=False)
        run("unsigned", empty, [change(signed=False)], [], ok=False)
        run("read only", empty, [change(writable=False)], ok=False)
        for case, op in (("zero primary", change(first_wire=bytes(32))),
                         ("zero secondary", change(second_wire=bytes(32))),
                         ("same keys", change(second_wire=v.mint)),
                         ("primary mismatch", change(first_wire=alternate)),
                         ("secondary mismatch", change(second_wire=alternate))):
            run(case, empty, [op], ok=False)

        rotate = v.instruction(b"\x20" + bytes(v.other), [v.market], signed=[v.owner, v.other])
        rotated = run("rotate", empty, [rotate], [v.signer, v.peer])
        compare(rotated, run("new authority", rotated, [change(signer=v.other)], [v.peer]))
        run("old authority", rotated, [install], ok=False)
        funded = run("funded", genesis, setup, [v.signer, v.peer], cpi=3)
        run("locked", funded, [install], ok=False)
        run("fund and reject", genesis, [*setup, install], [v.signer, v.peer], ok=False, cpi=3)

        # Each alternative SPL mint is an external input at genesis. No
        # account owned by the application is patched between instructions.
        for name, bad in (("decimals", v.patch(mint, 44, b"\x05")),
                          ("uninitialized", v.patch(mint, 45, b"\x00")),
                          ("invalid bool", v.patch(mint, 45, b"\x02")),
                          ("mint authority tag", v.patch(mint, 0, b"\x02")),
                          ("freeze authority tag", v.patch(mint, 46, b"\x02")),
                          ("short", v.Account(mint.lamports, mint.data[:-1], v.spl)),
                          ("long", v.Account(mint.lamports, mint.data + b"\x00", v.spl)),
                          ("foreign", v.Account(mint.lamports, mint.data, v.system))):
            start = run(("initialize", name), {**genesis, secondary: bad}, empty_ops)
            run((name, "secondary"), start, [install], ok=False)
            run((name, "primary"), start, [change(primary=secondary, second=v.mint)], ok=False)


def main():
    from check_economic import recipe as integrated
    v, reference_only = environment()
    suite = Transcript(v, integrated, reference_only)
    histories(v, suite)
    suite.finish(RUST, reference_only)


if __name__ == "__main__":
    main()
