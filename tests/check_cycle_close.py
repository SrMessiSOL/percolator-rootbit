"""Compare principal, claim and post-liquidation exits on one checked image."""
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_claims as claims
import check_distress as distress
import check_liquidation as liquidation
import check_settlement as settle
from check_settlement import Transcript, close, environment, opening, source

EXITS = "0310b4ac8bc91652e1db052a54764c66bba394ed7a4036b498dba91e2fcaf2f3"
PARTIAL = "61d8b4bbfdf8c75c0a6ed8ff94e535846dac79c824010648d76f76d45dfcede8"


def recipe():
    routes, options = settle.recipe()
    routes[1] = (30, source(HERE.parent / "src" / "cycle_close_v16.root"))
    routes.insert(1, claims.recipe()[0][0])
    options["allow_extra_accounts"] = False
    return routes, options


def exits(v, suite, i, state):
    """One matched pair after a public full liquidation, with no pending debt."""
    read = opening.value
    amount = read(state[v.portfolio].data, 196)
    assert amount > 0 and read(state[v.market].data, 893) == amount * claims.SCALE
    resolve = v.instruction(b"\x13", [v.market])
    ready = suite.run(("resolve", i), state, [resolve], [v.signer], slot=3)
    totals = [read(ready[k].data, 148) for k in (v.portfolio, v.peer_portfolio)]
    totals[1] += amount
    assert sum(totals) + read(ready[v.market].data, 765) == v.read(ready[v.vault], 64)
    finals = []
    for reverse in (False, True):
        step = ready
        for who in (reverse, not reverse):
            op = close(v, who)
            nxt = suite.run(("exit", i, reverse, who), step, [op], slot=4, cpi=1)
            dest = v.peer_user if who else v.user
            assert v.read(nxt[dest], 64) - v.read(step[dest], 64) == totals[who]
            assert v.read(step[v.vault], 64) - v.read(nxt[v.vault], 64) == totals[who]
            assert nxt[v.portfolio if who else v.peer_portfolio] == step[v.portfolio if who else v.peer_portfolio]
            assert read(nxt[v.market].data, 765) == read(ready[v.market].data, 765)
            assert read(nxt[v.market].data, 893) == (0 if who else read(step[v.market].data, 893))
            step = suite.run(("replay", i, reverse, who), nxt, [op], slot=5)
            assert all(step[k] == nxt[k] for k in step if k != v.PAYER)
        finals.append(step)
    assert finals[0] == finals[1]
    final = finals[0]
    assert read(final[v.market].data, 781) == read(final[v.market].data, 941, 8) == 0
    assert v.read(final[v.vault], 64) == read(final[v.market].data, 765)
    combined = suite.run(("combined", i), state, [resolve, close(v, True), close(v)],
                         [v.signer], slot=3, cpi=2)
    assert all(combined[k] == final[k] for k in combined if k != v.PAYER)
    suite.run(("rollback", i), state, [resolve, close(v, True), close(v, wrong_dest=True)],
              [v.signer], slot=3, cpi=1, success=False)
    return ready


def partial(v, suite, name, state):
    """Partial liquidation preserves the peer's basis above its open interest."""
    read = opening.value
    resolve = v.instruction(b"\x13", [v.market])
    ready = suite.run(("resolve", name), state, [resolve], [v.signer], slot=3)
    debtor, peer = close(v), close(v, True)
    original = read(ready[v.peer_portfolio].data, 442)
    left = read(ready[v.portfolio].data, 442)
    assert 0 < left < original
    assert read(ready[v.market].data, 1975) == read(ready[v.market].data, 1991) == left
    suite.run(("peer first", name), ready, [peer], slot=4, success=False)
    paid = suite.run(("principal", name), ready, [debtor], slot=4, cpi=1)
    capital = read(ready[v.portfolio].data, 148)
    assert v.read(ready[v.vault], 64) - v.read(paid[v.vault], 64) == capital
    assert v.read(paid[v.user], 64) - v.read(ready[v.user], 64) == capital
    assert read(paid[v.market].data, 941, 8) == 1
    assert read(paid[v.market].data, 893) == read(ready[v.market].data, 893)
    assert paid[v.peer_portfolio] == ready[v.peer_portfolio]
    replay = suite.run(("replay", name), paid, [debtor], slot=5)
    assert all(replay[k] == paid[k] for k in paid if k != v.PAYER)
    suite.run(("peer last", name), paid, [peer], slot=5, success=False)
    rollback = suite.run(("rollback", name), ready, [debtor, peer], slot=4, cpi=1, success=False)
    assert all(rollback[k] == ready[k] for k in ready if k != v.PAYER)
    return ready


def exit_controls(v, image, ready, full):
    """Changed account images exercise admission only, outside the compared corpus."""
    side = ready[v.peer_portfolio].data[369]
    if full:
        # Reject an inconsistent frozen K, epoch and basis before payment.
        fields = ((v.market, 1847 + 16*side, 16), (v.market, 2183 + 8*side, 8),
                  (v.peer_portfolio, 442, 16), (v.market, 893, 16))
    else:
        # Reject an inconsistent factor, effective interest and settled loss.
        fields = ((v.market, 1751 + 16*side, 16), (v.market, 1975 + 16*side, 16),
                  (v.portfolio, 196, 16))
    for key, pos, width in fields:
        old = ready[key]
        altered = v.number(opening.value(old.data, pos, width) + 1, width)
        state = {**ready, key: v.patch(old, pos, altered)}
        after, err, _, _, inner, _ = v.execute(image, state, [close(v, full)], [], 4)
        assert err and not inner, (key, pos)
        assert all(after[k] == state[k] for k in state if k != v.PAYER)


def main(combined=None):
    v, reference_only = environment()
    suite = Transcript(v, combined or recipe, reference_only)

    def crank_image(profile):
        if combined or v.original:
            return suite.image if combined else v.original
        from rb.dispatch import bundle
        routes, options = profile.recipe()
        return bundle(routes, **options)

    def liquidate(image, before, ix):
        paid = v.execute(image, before, [ix], [v.signer], 1)
        if combined and suite.compare:
            assert paid[:-1] == v.execute(v.original, before, [ix], [v.signer], 1)[:-1]
        assert paid[1] is None
        return paid[0]

    for i, (case, row) in enumerate(zip(claims.CASES, json.loads(claims.SNAPSHOTS.read_text()), strict=True)):
        opened, resolved = (liquidation.restore(v, x) for x in row)
        if v.original:
            assert claims.snapshots(v, *case) == (opened, resolved)
        claims.check_deposit(v, suite, opened, i, *case[2:])
        payout = claims.check_close(v, suite, resolved, i, *case[:2])
        if not reference_only:
            claims.guard_controls(v, suite.image, opened, *payout)
    suite.finish(claims.RUST_TRANSCRIPT, reference_only)
    suite.counts.clear()
    suite.digest = sha256()
    image = crank_image(liquidation)
    for i, (case, row) in enumerate(zip(liquidation.cases(), json.loads(liquidation.STATES.read_text()), strict=True)):
        before = liquidation.restore(v, row)
        if v.original:
            assert liquidation.refresh(v, *case) == before
        paid = liquidate(image, before, liquidation.crank(v))
        liquidation.verify(v, before, paid, *case)
        ready = exits(v, suite, i, paid)
        if not reference_only:
            exit_controls(v, suite.image, ready, full=True)
    suite.finish(EXITS, reference_only)
    suite.counts.clear()
    suite.digest = sha256()
    distress.marks.v = v
    rows = json.loads(distress.STATES.read_text())
    image = crank_image(distress)
    for name, case in distress.CASES.items():
        if not (name.startswith("partial-") or name == "drain"):
            continue
        state = distress.marks.deserialize(rows[name])
        if v.original:
            assert distress.generate(v, case) == state
        paid = liquidate(image, state, distress.crank(v))
        distress.verify(v, name, state, paid)
        ready = partial(v, suite, name, paid)
        if not reference_only:
            exit_controls(v, suite.image, ready, full=False)
    suite.finish(PARTIAL, reference_only)


if __name__ == "__main__":
    main()
