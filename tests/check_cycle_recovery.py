"""Reach asset shutdown and market recovery through public V16 instructions."""

from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_crank as marks
import check_distress as distress
from check_settlement import Transcript, close, environment, opening, source


def recipe():
    _, options = distress.recipe()
    options["errors"].update({"custom.80": 19, "custom.81": 26})
    routes = [(tag, source(HERE.parent / "src" / f"cycle_recovery_{name}_v16.root"))
              for tag, name in ((40, "shutdown"), (43, "forfeit"), (5, "crank"))]
    return routes, options


RUST = "3a0a6a80f0c386c43609225688a1438946b3efbb11a897f5babc6f9be01b7145"
value = opening.value


def shutdown(v, asset, *, hint=99_999, price=0, owner=None):
    data = struct.pack("<BBHQQ", 40, 3, asset, hint, price) + bytes(128)
    return v.instruction(data, [v.market], signed=[owner or v.owner])


def forfeit(v, asset, peer=False, *, budget=1, signer=None):
    owner = v.other if peer else v.owner
    data = struct.pack("<BH", 43, asset) + v.number(budget)
    return v.instruction(data, [v.market, v.peer_portfolio if peer else v.portfolio],
                         signed=[signer or owner])


def policy(v):
    return v.instruction(struct.pack("<BQQ", 38, 1000, 3), [v.market])


def role_isolation(v, suite, before):
    """Separate model controls. Discard all changed authority images after this check."""
    start = 1190 + 1797
    for offset in (88, 120, 368):
        fixture = {**before, v.market: v.patch(before[v.market], start + offset, bytes(v.other))}
        for index in (1, 2):
            ix = shutdown(v, index, owner=v.other)
            got = v.execute(suite.image, fixture, [ix], [v.peer], 1)
            if suite.compare:
                assert got[:-1] == v.execute(v.original, fixture, [ix], [v.peer], 1)[:-1]
            if index == 1 and offset == 368:
                assert got[1] is None and got[0][v.market].data[start + 528] == 5
            else:
                assert got[1] == "TransactionErrorInstructionError((1, Tagged(InstructionErrorCustom(8))))"
    print("6 separate authority-isolation controls")


def asset_recovery(v, suite):
    """Detach one selected leg, then settle both sides, including any untouched legs."""
    paths = (
        (1, 1, (0,), 0),
        (2, 2, (0, 1), 0),
        (3, 5, (2, 1, 0), 1),
        (14, 32, (4, 7, 13), 13),
    )
    for count, capacity, assets, selected in paths:
        state = v.address_data(capacity)
        pair = [v.signer, v.peer]
        state = suite.run(("open", selected, count), state, opening.setup(count), pair, 0, cpi=3)
        for i, asset in enumerate(assets):
            size = (100_000 + i * 51) * (-1 if asset % 2 else 1)
            state = suite.run(("trade", count, asset), state, [opening.trade(asset, size)], pair, 0)
        stop = shutdown(v, selected)
        suite.run(("no-delay", count), state, [stop], [v.signer], 1, success=False)
        before = suite.run(("delay", count), state, [policy(v)], [v.signer], 0)
        if count == 3:
            role_isolation(v, suite, before)
        for name, ix, signer, slot in (
            ("unauthorized", shutdown(v, selected, owner=v.other), v.peer, 1),
            ("absent", shutdown(v, count), v.signer, 1),
            ("zero", shutdown(v, selected, hint=0), v.signer, 1),
            ("price", shutdown(v, selected, price=1), v.signer, 1),
            ("stale", stop, v.signer, 1000),
            ("live", forfeit(v, selected), v.signer, 1),
        ):
            suite.run((name, count), before, [ix], [signer], slot, success=False)
        frozen = suite.run(("shutdown", count), before, [stop], [v.signer], 1)
        market = frozen[v.market].data
        start = 1190 + 1797 * selected
        assert market[start+528] == 5 and market[1058] == 0
        for at in (981, 989):
            assert v.read(frozen[v.market], at) == 1 + v.read(before[v.market], at)
        assert value(market, start + 216, 8) == value(market, start + 176, 8) == 1
        assert value(market, start + 537, 8) == value(market, start + 168, 8)
        assert frozen[v.vault] == before[v.vault]
        assert suite.run(("repeat", count), frozen, [stop], [v.signer], 2)[v.market] == frozen[v.market]
        suite.run(("budget", count), frozen, [forfeit(v, selected, budget=0)], [v.signer], 1,
                  success=False)
        suite.run(("wallet", count), frozen, [forfeit(v, selected, signer=v.other)], [v.peer], 1,
                  success=False)
        first = forfeit(v, selected)
        suite.run(("atomic", count), before, [stop, first, first], [v.signer], 1, success=False)
        resolve = v.instruction(b"\x13", [v.market])
        for reverse in (False, True):
            a = frozen
            for peer in (reverse, not reverse):
                owner = v.peer if peer else v.signer
                target = v.peer_portfolio if peer else v.portfolio
                other = v.portfolio if peer else v.peer_portfolio
                ix = forfeit(v, selected, peer)
                b = suite.run(("forfeit", count, reverse, peer), a, [ix], [owner], 2)
                assert a[other] == b[other] and a[v.vault] == b[v.vault]
                assert value(a[target].data, 148) == value(b[target].data, 148)
                assert v.read(a[v.market], 941) == v.read(b[v.market], 941) + 1
                assert v.read(a[target], 348) ^ v.read(b[target], 348) == 1 << assets.index(selected)
                for j, index in enumerate(assets):
                    pos = 356 + j * 144
                    if index == selected:
                        assert not b[target].data[pos]
                    else:
                        assert a[target].data[pos:pos+144] == b[target].data[pos:pos+144]
                suite.run(("again", count, reverse, peer), b, [ix], [owner], 2, success=False)
                a = b
            assert not any(a[v.market].data[start + 785:start + 833])
            ready = suite.run(("resolve", count, reverse), a, [resolve], [v.signer], 3)
            suite.run(("early", count, reverse), ready, [close(v, reverse)], [], 4, success=False)
            # One transaction pays both owners before the delay, with their signatures.
            paid = suite.run(("pay", count, reverse), ready,
                             [close(v, peer, signed=True) for peer in (reverse, not reverse)],
                             pair, 4, cpi=2)
            for portfolio, dest in ((v.portfolio, v.user), (v.peer_portfolio, v.peer_user)):
                principal = value(before[portfolio].data, 148)
                assert v.read(paid[dest], 64) - v.read(before[dest], 64) == principal
                assert value(paid[portfolio].data, 148) == v.read(paid[portfolio], 348) == 0
            insurance = value(before[v.market].data, 765)
            assert v.read(paid[v.vault], 64) == value(paid[v.market].data, 749) == insurance
            assert v.read(paid[v.market], 941) == 0


def market_recovery(v, suite):
    """Real histories only. Every step gets the preceding successful result."""
    marks.v = opening.v = v
    for case, chunk in (("capacity", 129_949_999), ("capacity", 80_000_000),
                        ("booked-long", 500_000)):
        size, prices, mm, im, move, fee, cap, _, floor = distress.CASES[case]

        def run(label, state, ops, signers, slot, *, cpi=0, success=True):
            return suite.run((case, chunk, label), state, ops, signers, slot, success=success, cpi=cpi)

        seed = v.address_data(1)
        seed[marks.THIRD] = seed[v.portfolio]
        ops = opening.setup(1)
        data = bytearray(v.init_message(1, 30, floor=floor, margin=mm, move=move, fee=fee, cap=cap))
        opening.put(data, 67, im, 8)
        opening.put(data, len(data)-32, chunk)
        ops[0] = v.instruction(bytes(data), [v.market], [v.mint])
        ops.append(v.instruction(b"\x01", [v.market, marks.THIRD]))
        state = run("open", seed, ops, [v.signer, v.peer], 0, cpi=3)
        state = run("configure", state, [marks.mark(62, 1_000_000, hint=0)], [v.signer], 0)
        state = run("position", state, [opening.trade(0, size)], [v.signer, v.peer], 0)
        slot = len(prices)
        for i, price in enumerate(prices, 1):
            target = v.portfolio if i == slot else marks.THIRD
            state = run(("push", i), state, [marks.mark(63, price, hint=i)], [v.signer], i)
            state = run(("settle", i), state, [marks.crank(target=target, hint=i)], [], i)
        # A failed liquidation cannot supply a pending ledger for the next instruction.
        ix = distress.crank(v)
        run("one-chunk", state, [ix], [v.signer], slot, success=False)
        configured = run("configure delay", state, [policy(v)], [v.signer], slot)
        frozen = run("shutdown", configured, [shutdown(v, 0)], [v.signer], slot)
        assert frozen[v.market].data[1718] == 5 and frozen[v.market].data[1058] == 0
        action = forfeit(v, 0)
        run("rollback", frozen, [action, ix], [v.signer], slot, success=False)
        pending = run("book", frozen, [action], [v.signer], slot)
        ledger, market = pending[v.portfolio].data, pending[v.market].data
        domain = int(size > 0)
        debt = value(state[v.portfolio].data, 8980)
        draw = value(frozen[v.market].data, 1190 + 1011 + 16 * domain)
        unpaid = debt - draw - chunk
        assert unpaid > 0 and ledger[9057] == 1 and ledger[9080] == domain
        assert value(ledger, 9081) == debt and value(ledger, 9145) == draw
        assert value(ledger, 9161) == chunk and value(ledger, 9225) == unpaid
        assert int.from_bytes(ledger[164:180], "little", signed=True) == -unpaid
        assert value(market, 765) + draw == value(state[v.market].data, 765)
        assert value(market, 749) == value(market, 765) + draw + value(market, 781) + value(ledger, 196)
        assert value(market, 1190 + 1075 + 8 * domain, 8) == 1
        assert value(market, 941, 8) == 3
        scaled = value(market, 1190 + 721 + 16 * domain) * abs(size)
        assert scaled + value(market, 1190 + 897 + 16 * domain) == chunk * 10**21
        assert state[v.peer_portfolio] == pending[v.peer_portfolio]
        assert state[v.vault] == pending[v.vault]
        # Separate conservation checks. Altered states cannot feed the live sequence.
        if suite.image != v.original:
            for account, at in ((v.portfolio, 9225), (v.market, 1190 + 721 + 16 * domain),
                                (v.market, 1190 + 1075 + 8 * domain)):
                old = pending[account]
                damaged = v.patch(old, at, bytes([old.data[at] ^ 1]))
                trial = {**pending, account: damaged}
                got = v.execute(suite.image, trial, [ix], [v.signer], slot+2)
                assert got[1] and not got[4]
        deadline = value(ledger, 9105, 8)
        assert deadline == slot + 1
        for now in (slot, deadline):
            run(("not expired", now), pending, [distress.crank(v, 99_999)], [v.signer], now, success=False)
        next_slot = deadline + 1
        resolve = v.instruction(b"\x13", [v.market])
        run("late failure", pending, [ix, resolve], [v.signer], next_slot, success=False)
        recovery = run("expired", pending, [ix], [v.signer], next_slot)
        expected = v.patch(pending[v.market], 1045, v.number(next_slot, 8))
        expected = v.patch(expected, 1056, bytes([1, 4, 2]))
        assert recovery[v.market] == expected and recovery[v.portfolio] == pending[v.portfolio]
        repeat = run("already declared", recovery, [ix], [v.signer], next_slot+1)
        assert repeat[v.market] == expected
        run("locked", recovery, [resolve], [v.signer], next_slot+1, success=False)
        run("payout locked", recovery, [close(v, True, signed=True)], [v.peer], next_slot+1, success=False)


def main(combined=None):
    v, reference_only = environment()
    if combined is None and not reference_only:
        from check_economic import recipe as combined
    suite = Transcript(v, combined or recipe, reference_only)
    asset_recovery(v, suite)
    market_recovery(v, suite)
    suite.finish(RUST, reference_only)


if __name__ == "__main__":
    main()
