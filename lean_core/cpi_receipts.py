"""Generic classic-SPL receipt accounting for closed-world local VM histories.

This is a model proof and a concrete state reconciliation, not a universal
proof of arbitrary external program bytecode or the caller's business logic.
"""
from struct import unpack_from

MAX = 2**64 - 1


def transfer(source, destination, amount):
    return source - amount, destination + amount


def prove():
    from z3 import And, Ints, Not, Solver, sat, unsat
    src, dst, qty, liability = Ints("src dst qty liability")
    a, b = transfer(src, dst, qty)
    bounds = And(0 <= src, src <= MAX, 0 <= dst, dst <= MAX,
                 0 <= qty, qty <= src, qty <= MAX - dst)
    s = Solver()
    s.add(bounds, qty > 0)
    assert s.check() == sat, "empty transfer domain"
    obligations = {
        "u64 preservation": And(0 <= a, a <= MAX, 0 <= b, b <= MAX),
        "conservation": a + b == src + dst,
        "exact movement": And(src - a == qty, b - dst == qty),
        "covered liability receiving funds":
            And(liability >= 0, liability <= dst) == And(liability >= 0, liability + qty <= b),
        "covered liability paying funds":
            And(liability >= qty, liability <= src) == And(liability >= qty, liability - qty <= a),
    }
    for label, proposition in obligations.items():
        s = Solver()
        s.add(bounds, Not(proposition))
        assert s.check() == unsat, label
        print("CPI arithmetic model: proved", label)
    s = Solver()
    s.add(bounds, qty > 0, a + dst != src + dst)
    assert s.check() == sat, "missing-credit model must not conserve"
    print("CPI arithmetic model: non-vacuity and missing-credit control passed")


def account_view(state, token, mint):
    result = {}
    for key, acc in state.items():
        if acc is not None and acc.owner == token and len(acc.data) == 165:
            assert acc.data[:32] == bytes(mint) and acc.data[108] == 1
            # The fixture uses ordinary non-native non-delegated accounts.
            assert not any(acc.data[72:76]) and not any(acc.data[109:113])
            result[key] = (unpack_from("<Q", acc.data, 64)[0], bytes(acc.data[32:64]))
    return result


def reconcile(before, after, receipts, *, token, mint, failed):
    old, new = (account_view(s, token, mint) for s in (before, after))
    if failed:
        assert old == new, "failed transaction token rollback"
        return (0, 0, 1)
    assert set(old) <= set(new), "unexpected token account removal"
    balances = {key: value for key, (value, _) in old.items()}
    initialized = set()
    count = 0
    decimals = before[mint].data[44]
    for _, program, keys, data in receipts:
        if program != token:
            continue
        if data and data[0] in (1, 16, 18):
            # Account initialization is permitted only for a newly created
            # zero-balance account of this mint.
            key = keys[0]
            assert keys[1] == mint and key not in balances and key in new
            balances[key] = 0
            initialized.add(key)
            continue
        assert len(data) == 10 and data[0] == 12 and data[9] == decimals, "unexpected token CPI"
        src, used_mint, dst, authority = keys
        assert src != dst and used_mint == mint
        assert src in balances and dst in balances
        assert new[src][1] == bytes(authority)
        qty = unpack_from("<Q", data, 1)[0]
        assert qty <= balances[src] and qty <= MAX - balances[dst]
        balances[src], balances[dst] = transfer(balances[src], balances[dst], qty)
        count += 1
    assert initialized == set(new) - set(old), "unobserved initialization"
    assert balances == {key: amount for key, (amount, _) in new.items()}, "CPI receipt and state disagree"
    assert all(new[key][1] == owner for key, (_, owner) in old.items())
    assert sum(balances.values()) == sum(amount for amount, _ in old.values())
    return (count, len(initialized), 0)


if __name__ == "__main__":
    prove()
