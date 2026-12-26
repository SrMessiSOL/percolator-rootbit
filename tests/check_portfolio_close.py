"""Check owner-authorized dematerialization with real transaction rollback."""
from check_settlement import close, opening

RUST = "b5ae7e72e93119233b581add58619b98ef8db7b9ce052adfd3f03bff7ac9aa9b"


def histories(v, suite):
    both = [v.signer, v.peer]
    for capacity in (1, 3, 14, 32):
        slots = min(capacity, 14)
        setup = opening.setup(slots)
        initial = v.address_data(capacity)
        first = v.instruction(b"\x08", [v.market, v.portfolio])
        second = v.instruction(b"\x08", [v.market, v.peer_portfolio], signed=[v.other])

        def run(name, state, ops, signers=(), *, ok=True, cpi=0, slot=0):
            return suite.run(("close portfolio", capacity, name), state, ops, signers, slot,
                             success=ok, cpi=cpi)

        def verify(before, after, keys):
            expected = bytearray(before[v.market].data)
            opening.put(expected, 949, v.read(before[v.market], 949) - len(keys), 8)
            assert after[v.market].data == expected
            assert after[v.market].owner == before[v.market].owner
            assert all(after[k] is None for k in keys)
            assert after[v.market].lamports == sum(before[k].lamports for k in [v.market, *keys])
            assert all(before[k] == after[k] for k in before if k not in [v.PAYER, v.market, *keys])

        empty = run("initialize", initial, setup[:2], [v.signer])
        out = run("live", empty, [first], [v.signer])
        verify(empty, out, [v.portfolio])
        joined = run("same transaction", initial, [*setup[:2], first], [v.signer])
        assert all(joined[k] == out[k] for k in out if k != v.PAYER)
        unsigned = v.Instruction(v.program, first.data, [v.Meta(v.owner, False, False), *first.accounts[1:]])
        wrong = v.instruction(first.data, [v.market, v.portfolio], signed=[v.other])
        run("unsigned", empty, [unsigned], ok=False)
        run("unauthorized", empty, [wrong], [v.peer], ok=False)
        run("late failure", empty, [first, v.instruction(b"\xff", [v.market])], [v.signer], ok=False)
        funded = run("deposit", initial, setup, both, cpi=3)
        run("funded", funded, [first], [v.signer], ok=False)
        active = run("position", funded, [opening.trade(slots-1, -100_000)], both)
        run("position locked", active, [second], [v.peer], ok=False)
        resolved = run("resolve", funded, [v.instruction(b"\x13", [v.market])], [v.signer], slot=3)
        pay = [close(v, signed=True), close(v, True, signed=True)]
        paid = run("settle", resolved, pay, both, cpi=2, slot=5)
        settled = run("both", paid, [first, second], both, slot=5)
        verify(paid, settled, [v.portfolio, v.peer_portfolio])
        together = run("atomic payout and exit", resolved, [*pay, first, second], both, cpi=2, slot=5)
        assert all(together[k] == settled[k] for k in settled if k != v.PAYER)
        run("atomic rollback", resolved, [*pay, first, second, v.instruction(b"\xff", [v.market])],
            both, cpi=2, ok=False, slot=5)
