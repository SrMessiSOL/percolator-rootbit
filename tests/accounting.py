"""Independent conservation checks for the matched portfolio experiment."""


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(buf, i, n=16, signed=False):
    require(0 <= i <= len(buf)-n, "truncated state")
    return int.from_bytes(buf[i:i+n], "little", signed=signed)


def trade_balance(v, before, after, ix):
    """Check observed fee redistribution separately from the leg reconstruction."""
    old = before[v.market].data
    new = after[v.market].data
    asset = read(ix.data, 1, 2)
    base = 1190 + asset * 1797
    delta = read(ix.data, 3, signed=True)
    price = read(old, base+537, 8)
    rate = max(read(old, 144, 8), read(ix.data, 27, 8))
    # Independent ceiling division. Each side can pay only its own capital.
    notional = -((-abs(delta) * price) // 1_000_000)
    quoted = -((-notional * rate) // 10_000)
    charged = 0
    for sign, key in ((1, v.portfolio), (-1, v.peer_portfolio)):
        a, b = before[key].data, after[key].data
        paid = min(quoted, read(a, 148))
        require(read(b, 148) == read(a, 148) - paid, "principal debit")
        require(read(a, 164, signed=True) == read(b, 164, signed=True) == 0, "unexpected trade PnL")
        offset = base + (1011 if delta * sign > 0 else 1027)
        require(read(new, offset) - read(old, offset) == paid, "side budget")
        charged += paid
    require(read(old, 781) - read(new, 781) == charged, "aggregate debit")
    require(read(new, 765) - read(old, 765) == charged, "insurance credit")
    require(read(new, 925) - read(old, 925) == charged, "budget credit")
    require(before[v.vault] == after[v.vault], "token custody changed")
    for states, m in ((before, old), (after, new)):
        cash = read(states[v.vault].data, 64, 8)
        require(cash == read(m, 749) == read(m, 765) + read(m, 781), "custody equation")
        require(read(m, 781) == sum(read(states[k].data, 148) for k in
                                    (v.portfolio, v.peer_portfolio)), "unmatched principal")


def prove_accounting():
    """Z3 over mathematical integers, with explicit packed-domain bounds."""
    import z3 as z

    def prove(premises, conclusion, label):
        solver = z.Solver()
        solver.set(timeout=5000)
        solver.add(*premises)
        require(solver.check() == z.sat, f"missing witness for {label}")
        solver.add(z.Not(conclusion))
        require(solver.check() == z.unsat, f"unproved {label}")

    a, b, insurance, quote, principal, vault = z.Ints("a b insurance quote principal vault")
    paid_a = z.If(a < quote, a, quote)
    paid_b = z.If(b < quote, b, quote)
    fees = paid_a + paid_b
    safe = [a >= 0, b >= 0, insurance >= 0, quote >= 0, quote < 2**128,
            a + b == principal, principal + insurance == vault, vault < 2**128]
    prove(safe, z.And(a >= paid_a, b >= paid_b, fees >= 0,
                      0 <= principal-fees, insurance+fees < 2**128,
                      vault == (a-paid_a)+(b-paid_b)+(insurance+fees)), "fee conservation")

    # Net includes a pre-existing signed claim. Loss consumes principal once.
    net = z.Int("net")
    debit = z.If(net >= 0, 0, z.If(-net > a, a, -net))
    left = net + debit
    prove(safe + [net > -(2**127), net < 2**127],
          z.And(debit >= 0, a-debit >= 0, principal-debit == a-debit+b,
                a-debit + left == a+net, (principal-debit) + insurance + debit == vault,
                z.Implies(left < 0, a == debit), z.Implies(net >= 0, debit == 0),
                z.Implies(a-debit > 0, left >= 0)), "principal and residual PnL")

    # Matched unscaled numerators are opposite. V16 floors each component
    # independently. Each pair contributes either zero or a single atom of dust.
    k, f = z.Ints("k f")
    den = 10**15 * 10**6
    both = k/den + (-k)/den + f/den + (-f)/den
    residue = z.If(k % den == 0, 0, 1) + z.If(f % den == 0, 0, 1)
    prove([], z.And(both == -residue, both >= -2, both <= 0), "paired rounding")
