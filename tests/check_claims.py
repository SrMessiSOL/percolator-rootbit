"""Settle a fully backed winner and independently reconcile both source domains."""
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_liquidation import restore
from check_settlement import ERRORS, Transcript, close, environment, opening, source

RUST_TRANSCRIPT = "f80732ce810d478f6183ee8c16ce9cfe36ca59af0bbe924e749ef9930e5a4149"
SNAPSHOTS = HERE / "claim_states.json"
SCALE = 10**12
# Signed quantity, next price, provider domain and provider deposit in atoms.
CASES = (
    (1_000_000, 1_100_000, 1, 0),
    (-1_000_000, 900_000, 0, 0),
    (1_000_001, 900_000, 0, 200_000),
    (-1_111_111, 1_190_000, 1, 377),
    (1_200_000, 913_557, 1, 97_761),
    (-1_000_000, 1_100_000, 0, 100),
)


def recipe():
    routes = [(tag, source(HERE.parent / "src" / f"{name}_v16.root"))
              for tag, name in ((24, "claim_reserve"), (30, "claim"))]
    # A sixth account on 24 would request a provider ledger.
    return routes, dict(outline=True, decode_first=True, allow_extra_accounts=False,
                        errors={**ERRORS, "custom.43": 19, "custom.44": 6})


def topup(v, domain, amount, expiry=50, *, other=False):
    msg = b"\x18" + v.number(domain, 2) + v.number(amount) + v.number(expiry, 8)
    return v.instruction(msg, [v.market, v.user, v.vault], [v.spl], [v.other if other else v.owner])


def snapshots(v, quantity, price, domain, deposit):
    def execute(state, ops, slot=0, *, both=False):
        signers = [v.signer, v.peer] if both else [v.signer]
        result, err, *_ = v.execute(v.original, state, ops, signers, slot)
        assert err is None, (ops[0].data[0], err)
        return result

    def mark(tag, slot, quote):
        return v.instruction(struct.pack("<BHQQ", tag, 0, slot, quote), [v.market])

    state = execute(v.address_data(1), opening.setup(1), both=True)
    state = execute(state, [mark(62, 0, 1_000_000)])
    opened = execute(state, [opening.trade(0, quantity)], both=True)
    funded = execute(opened, [topup(v, domain, deposit)])
    state = execute(funded, [mark(63, 1, price)], 1)
    for key in (v.portfolio, v.peer_portfolio):
        ix = v.instruction(struct.pack("<BQBHB", 5, 1, 1, 0, 0), [v.market, key])
        state = execute(state, [ix], 1)
    return opened, execute(state, [v.instruction(b"\x13", [v.market])], 3)


def reconcile(v, state):
    read = opening.value
    book = state[v.market].data
    accounts = [state[k].data for k in (v.portfolio, v.peer_portfolio)]
    assert read(book, 781) == sum(read(p, 148) for p in accounts)
    assert read(book, 797) == sum(read(p, 164) for p in accounts) == read(book, 829)
    assert read(book, 813) == read(book, 877) == read(book, 797) * SCALE
    assert read(book, 941, 8) == sum(read(p, 348, 8) for p in accounts)
    assert read(book, 765) == read(book, 925) == read(book, 2201) + read(book, 2217)
    assert read(book, 893) == read(book, 2657) + read(book, 2754)
    for d in (0, 1):
        credit, bucket = 2281 + 184*d, 2649 + 97*d
        claims = sum(read(p, 2672) for p in accounts if read(p, 2660, 4) == d)
        assert read(book, credit) == read(book, credit + 16) == claims
        assert read(book, credit + 32) == read(book, bucket + 8) >= claims
        assert read(book, credit + 48) == read(book, credit + 64) == read(book, bucket + 40)
    assert read(book, 893) % SCALE == 0
    assert read(book, 749) == read(book, 781) + read(book, 765) + read(book, 893) // SCALE
    assert read(book, 749) == v.read(state[v.vault], 64)
    assert sum(v.read(state[k], 64) for k in (v.vault, v.user, v.peer_user)) == 2_000_000_000


def check_deposit(v, suite, opened, i, d, amount):
    ix = topup(v, d, amount)
    result = suite.run(("deposit", i), opened, [ix], [v.signer], slot=0, cpi=int(bool(amount)))
    reconcile(v, result)
    assert v.read(opened[v.user], 64) - v.read(result[v.user], 64) == amount
    assert opening.value(result[v.market].data, 2657 + 97*d) == amount * SCALE
    extra = suite.run(("refill", i), result, [topup(v, d, 1)], [v.signer], slot=0, cpi=1)
    reconcile(v, extra)
    assert opening.value(extra[v.market].data, 2657 + 97*d) == (amount + 1) * SCALE
    suite.run(("expiry", i), extra, [topup(v, d, 1, 51)], [v.signer], slot=0, success=False)
    for label, invalid in (("expired", topup(v, d, 1, 0)), ("domain", topup(v, 2, 1)),
                           ("overflow", topup(v, d, 2**64)), ("funds", topup(v, d, 500_000_000))):
        suite.run((label, i), opened, [invalid], [v.signer], slot=0, success=False)
    suite.run(("authority", i), opened, [topup(v, d, 1, other=True)], [v.peer], slot=0, success=False)
    suite.run(("atomic-deposit", i), opened, [topup(v, d, 1), topup(v, d, 1, 51)],
              [v.signer], slot=0, success=False, cpi=1)

def check_close(v, suite, state, i, quantity, price):
    read = opening.value
    gain = abs(quantity * (price - 1_000_000)) // 1_000_000
    domain = int(price > 1_000_000)
    winner = quantity * (price - 1_000_000) < 0
    assert read(state[v.market].data, 797) == gain
    assert read(state[v.market].data, 2281 + 184*domain) == gain * SCALE
    reconcile(v, state)

    def settle(before, second, label, expected, slot):
        ix = close(v, second, fee=2**100 + i)
        after = suite.run((label, i), before, [ix], slot=slot, cpi=int(expected > 0))
        reconcile(v, after)
        recipient = v.peer_user if second else v.user
        assert v.read(before[v.vault], 64) - v.read(after[v.vault], 64) == expected
        assert v.read(after[recipient], 64) - v.read(before[recipient], 64) == expected
        assert read(before[v.market].data, 765) == read(after[v.market].data, 765)
        return after

    # The first close detaches a winner. Only the last blocker enables payout.
    capital = [read(state[k].data, 148) for k in (v.portfolio, v.peer_portfolio)]
    waiting = settle(state, winner, "wait", 0, 4)
    assert read(waiting[v.market].data, 797) == gain
    again = settle(waiting, winner, "wait-again", 0, 5)
    assert all(again[k] == waiting[k] for k in waiting if k != v.PAYER)
    ready = settle(again, not winner, "clear", capital[not winner], 6)
    payout = capital[winner] + gain
    # A late caller still uses the frozen resolution slot for reserve expiry.
    final = settle(ready, winner, "late", payout, 51)
    replay = settle(final, winner, "replay", 0, 52)
    assert all(replay[k] == final[k] for k in final if k != v.PAYER)
    other = settle(state, not winner, "reverse", capital[not winner], 4)
    reverse = settle(other, winner, "pay", payout, 5)
    assert all(final[k] == reverse[k] for k in final if k != v.PAYER)
    ordered = [close(v, winner), close(v, not winner), close(v, winner)]
    together = suite.run(("together", i), state, ordered, slot=7, cpi=2)
    assert all(final[k] == together[k] for k in final if k != v.PAYER)
    suite.run(("atomic-pair", i), state,
              [*ordered, v.instruction(b"\xff", [v.market], signed=())],
              slot=7, success=False, cpi=2)
    m, n = state[v.market].data, final[v.market].data
    assert read(n, 797) == read(n, 781) == read(n, 941, 8) == 0
    assert read(n, 893) == read(m, 893) - gain * SCALE
    assert read(n, 2689 + domain*97) == gain * SCALE
    opposite = 2649 + (1-domain)*97
    assert m[opposite:opposite+97] == n[opposite:opposite+97]
    suite.run(("bad-destination", i), ready, [close(v, winner, wrong_dest=True)],
              slot=7, success=False)
    suite.run(("atomic-payout", i), ready,
              [close(v, winner), v.instruction(b"\xff", [v.market], signed=())],
              slot=7, success=False, cpi=1)
    suite.run(("locked", i), state, [topup(v, domain, 1)], [v.signer], slot=4, success=False)
    return ready, winner, domain


def guard_controls(v, image, opened, ready, winner, domain):
    # Outside Rust parity. The experiment rejects unsupported ledger accounts,
    # stale reserves and inconsistent amounts before authorizing any CPI.
    ix = topup(v, domain, 1)
    ledger = v.Instruction(v.program, ix.data, [*ix.accounts, v.Meta(v.portfolio, False, True)])
    _, err, _, _, inner, _ = v.execute(image, opened, [ledger], [v.signer], 0)
    assert err and not inner
    key = v.peer_portfolio if winner else v.portfolio
    credit, bucket = 2281 + domain*184, 2649 + domain*97
    for k, pos, width, delta in ((v.market, 893, 16, 1), (v.market, credit+32, 16, -1),
                                 (v.market, bucket+8, 16, -1), (v.market, bucket+24, 16, 1),
                                 (v.market, credit+160, 16, -1), (v.market, 941, 8, 1),
                                 (v.vault, 64, 8, -1), (key, 2672, 16, 1),
                                 (key, 2688, 16, 1), (v.market, bucket+88, 8, None)):
        old = ready[k]
        value = 3 if delta is None else opening.value(old.data, pos, width) + delta
        changed = {**ready, k: v.patch(old, pos, v.number(value, width))}
        _, err, _, _, inner, _ = v.execute(image, changed, [close(v, winner)], [], 7)
        assert err and not inner, (k, pos)


def prove_claims():
    """Mathematical integers over the exact backing and SPL bounds of this model."""
    import z3 as z

    def prove(premises, result):
        solver = z.Solver()
        solver.set(timeout=5000)
        solver.add(*premises)
        assert solver.check() == z.sat
        solver.add(z.Not(result))
        assert solver.check() == z.unsat

    a, b, insurance, reserve, other, vault, gain, top = z.Ints(
        "winner loser insurance reserve other vault gain top")
    safe = [a > 0, b > 0, insurance >= 0, reserve >= 0, other >= 0,
            vault == a + b + insurance + reserve + other, vault < 2**64]
    prove(safe + [top >= 0, vault + top < 2**64],
          z.And((reserve+top)*SCALE < 2**128,
                (vault+top-a-b-insurance)*SCALE == reserve*SCALE + top*SCALE + other*SCALE))

    # A blocked winner retains capital and gain. The first unblocked
    # close pays both once. Only its own reserve funds the gain.
    blocked = z.Bool("blocked")
    first = z.If(blocked, 0, a + gain)
    principal_left = z.If(blocked, a, 0)
    claim_left = z.If(blocked, gain, 0)
    reserve_left = reserve - (gain - claim_left)
    second = principal_left + claim_left
    prove(safe + [gain > 0, gain <= reserve],
          z.And(first + second == a + gain, first + second + b <= vault,
                z.Or(first == 0, second == 0), reserve_left >= claim_left,
                vault - first == principal_left + b + insurance + reserve_left + other,
                vault - first - second - b == reserve - gain + insurance + other,
                reserve_left*SCALE - claim_left*SCALE == (reserve-gain)*SCALE))
    print("2 conservation checks over deposit and both close orders")


def main():
    v, reference_only = environment()
    prove_claims()
    suite = Transcript(v, recipe, reference_only)
    rows = json.loads(SNAPSHOTS.read_text())
    for i, (case, row) in enumerate(zip(CASES, rows, strict=True)):
        opened, resolved = (restore(v, x) for x in row)
        if v.original:
            assert snapshots(v, *case) == (opened, resolved)
        quantity, price, domain, deposit = case
        check_deposit(v, suite, opened, i, domain, deposit)
        ready = check_close(v, suite, resolved, i, quantity, price)
        if not reference_only:
            guard_controls(v, suite.image, opened, *ready)
    suite.finish(RUST_TRANSCRIPT, reference_only)
    if not reference_only:
        print(11 * len(CASES), "additional reserve and claim guard rollbacks")


if __name__ == "__main__":
    main()
