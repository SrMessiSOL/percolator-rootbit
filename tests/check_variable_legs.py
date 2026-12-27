"""Fresh public portfolios with every additional count from four to fourteen."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_many_live import BASE, STEP, UNIT, SCALE, equal, marks, observe, opening, setup
from check_settlement import environment, Transcript

RUST = "8761c21f49e4b912f832b69510f6dde93266961f8ef4c8225739d4bb3b6fe84d"


def partial_hints(v, suite, state):
    # Known non-equivalence, outside the common digest and meter. Rust can
    # service three of four positions while observing an idle instrument.
    ix = observe(v, v.portfolio, (13, 12, 11, 0))
    for image, commits, digest in (
        (v.original, True, "70b6cf9145fe13f5e34824378e60739dcdbb387de13809a6c691cdccc55f1800"),
        (suite.image, False, "4745c25a62005276ec27e8a38d2d4a9f8e16119d1233959fc76e7b2fbf5918c8"),
    ):
        if image is None or (not commits and image == v.original):
            continue
        control = Transcript(v, lambda: ([], {}), True)
        control.image = image
        after = control.run("partial hints", state, [ix], [], 1, success=commits)
        assert control.digest.hexdigest() == digest
        assert v.read(after[v.portfolio], 196) == (90_000_009 if commits else 0)


def histories(v, suite):
    marks.v = v
    value = opening.value
    both = [v.signer, v.peer]
    for n in range(4, 15):
        # Descending storage order, with the highest instrument always first.
        ids = tuple(reversed(range(14 - n, 14)))
        debtor, winner = (v.portfolio, v.peer_portfolio) if n % 2 == 0 else (v.peer_portfolio, v.portfolio)
        total = 550_000_000 if n in (8, 13) else 480_000_000
        quantities = [(total // n + 11 * i) * (1 if i % 2 else -1) for i in range(n)]
        prices = [1_250_000 if q < 0 else 750_000 for q in quantities]

        def run(label, state, ops, signers=(), slot=1, *, ok=True, cpi=0):
            return suite.run(("variable marks", n, label), state, ops, signers, slot, success=ok, cpi=cpi)

        state = run("init", v.address_data(32), setup(v, 14, 8000, 9000), both, 0, cpi=3)
        state = run("configure", state, [marks.mark(62, UNIT, i) for i in ids], [v.signer], 0)
        orders = [opening.trade(i, q if debtor == v.portfolio else -q) for i, q in zip(ids, quantities)]
        for offset in range(0, n, 2):
            state = run(("trade", offset), state, orders[offset:offset+2], both, 0)
        pushes = [marks.mark(63, p, i) for i, p in zip(ids, prices)]
        start = run("push", state, pushes, [v.signer])
        if n == 4:
            partial_hints(v, suite, start)
        ix = observe(v, debtor, ids)
        backward = observe(v, debtor, ids[::-1])
        assert len(ix.data) == 10 + 3 * n

        def with_data(data):
            return v.Instruction(v.program, data, ix.accounts)

        duplicate = observe(v, debtor, ids[:-1] + ids[:1])
        for reason, bad in (
            ("duplicate", duplicate),
            ("out of range", observe(v, debtor, ids[:-1] + (14,))),
            ("high byte", observe(v, debtor, ids[:-1] + (256 + ids[-1],))),
            ("feed count", with_data(ix.data[:-1] + b"\x01")),
            ("short", with_data(ix.data[:-1])),
            ("long", with_data(ix.data + b"\x00")),
            ("count", with_data(ix.data[:9] + bytes([n-1]) + ix.data[10:])),
        ):
            run(reason, start, [bad], ok=False)

        marked = run("debit", start, [ix])
        equal(v, marked, run("reverse", start, [backward]))
        run("late duplicate", start, [backward, duplicate], ok=False)
        assert marked[winner] == start[winner] and marked[v.vault] == start[v.vault]
        market, portfolio = marked[v.market].data, marked[debtor].data
        assert value(market, 981, 8) == value(portfolio, 9028, 8) == n
        assert value(market, 1021, 8) == value(portfolio, 9012, 8) == 2 * n
        mask = (1 << n) - 1
        assert value(portfolio, 348, 8) == value(portfolio, 9044, 8) == mask
        loss = gain = 0
        for i, q, p in zip(ids, quantities, prices):
            delta = abs(q) * abs(p - UNIT)
            debit = -(-delta // UNIT)
            loss += debit
            gain += delta // UNIT
            assert value(market, BASE + STEP * i + 1467 + 97 * int(q < 0)) == debit * SCALE
        for i in set(range(32)) - set(ids):
            at = BASE + STEP * i
            assert market[at:at+STEP] == start[v.market].data[at:at+STEP]
        cash = value(start[debtor].data, 148) - loss
        assert value(portfolio, 148) == cash and value(portfolio, 196) == loss
        assert value(market, 893) == loss * SCALE
        assert value(market, 749) == value(market, 781) + value(market, 765) + loss

        # Two continuations of the same public prefix. A peer refresh changes
        # the risk epoch, so liquidation must use the prior certificate.
        peer = run("credit", marked, [observe(v, winner, ids[1:] + ids[:1])])
        assert peer[debtor] == marked[debtor] and peer[v.vault] == marked[v.vault]
        assert value(peer[winner].data, 164) == value(peer[v.market].data, 797) == gain
        assert value(peer[winner].data, 9028, 8) == 2 * n
        reduced = run("liquidate", marked, [backward])
        assert reduced[winner] == marked[winner] and reduced[v.vault] == marked[v.vault]
        after = reduced[debtor].data
        left = value(after, 442)
        assert left < abs(quantities[0]) and bool(left) == (n not in (8, 13))
        assert after[500:2660] == portfolio[500:2660]
        assert value(after, 348, 8) == value(after, 9044, 8) == mask - int(not left)
        assert v.read(reduced[v.market], 941) == 2 * n - int(not left)
        at = BASE + STEP * ids[0]
        final = reduced[v.market].data
        assert final[BASE:at] == market[BASE:at] and final[at+STEP:] == market[at+STEP:]
        assert value(final, at + 785) == value(final, at + 801) == left

        def maintenance(first):
            notionals = [-(-abs(q) * p // UNIT) for q, p in zip((first, *quantities[1:]), prices) if q]
            return sum(max(UNIT, amount * 8000 // 10000) for amount in notionals)

        assert maintenance(left + 1) > cash
        assert not left or maintenance(left) <= cash
        assert value(after, 8964) == maintenance(left)
        assert value(after, 8980) == max(0, maintenance(left) - cash)


def main():
    from check_economic import recipe
    v, reference_only = environment()
    suite = Transcript(v, recipe, reference_only)
    histories(v, suite)
    suite.finish(RUST, reference_only)
    if reference_only:
        assert suite.digest.hexdigest() == RUST


if __name__ == "__main__":
    main()
