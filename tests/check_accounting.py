"""Compare one-leg accounting projections with fresh or recorded Rust receipts."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_multislot as opening
from accounting import prove_accounting, read, require, trade_balance
from rb import ir
from rb.compiler import compile_program

FIXTURE = HERE.parent / "fixtures" / "rust-accounting.json"
DIGEST = "ee785dabfa05a312ba233984428db53ecd8e4aa085e065f8b88ba11dba17b2e0"


def projection(state, dest):
    p, m = state[dest].data, state[v.market].data
    short = read(p, 369, 1)
    require(read(p, 348, 8) == 1 and read(p, 356, 1) == 1 and short in (0, 1), "one active leg")
    require(read(p, 357, 4) == 0 and read(p, 361, 8) == read(m, 1702, 8), "wrong market")
    qty = read(p, 370, signed=True)
    require(qty and (qty < 0) == bool(short), "side mismatch")
    args = [abs(qty), read(p, 386),
            read(m, 1190+593+16*short, signed=True), read(m, 1190+625+16*short, signed=True)]
    values = [read(p, 148), read(p, 164, signed=True), read(p, 196), read(p, 244+32*short),
              read(p, 260+32*short), read(p, 402, signed=True), read(p, 418, signed=True),
              read(m, 781), read(m, 797)]
    return args, values


def collect():
    from check_v16_policy import CONTROL
    require(sha256(v.original).hexdigest() == CONTROL, "unexpected Rust reference")
    rows = []

    def execute(state, ops, slot=0, both=False):
        signers = (v.signer, v.peer) if both else (v.signer,)
        after, err, wire, fee, inner, _ = v.execute(v.original, state, ops, signers, slot)
        require(err is None, f"reference failure at slot {slot} tag {ops[-1].data[0]} {err}")
        return after, sha256(wire).hexdigest()

    def mark(tag, slot, price):
        return v.instruction(struct.pack("<BHQQ", tag, 0, slot, price), [v.market])

    def crank(dest, t):
        return v.instruction(struct.pack("<BQBHB", 5, t, 1, 0, 0), [v.market, dest])

    for q, price, funding in [(1_000_000, 1_100_000, False), (1_000_001, 900_000, False),
                              (-1_111_111, 1_190_000, False), (1_000_000, 2_000_000, True),
                              (-2_000_001, 500_000, True)]:
        ops = opening.setup(1)
        if funding:
            msg = bytearray(ops[0].data)
            for offset, x in ((131, 100), (139, 1), (147, 1000), (155, 10)):
                opening.put(msg, offset, x, 8)
            ops[0] = v.instruction(bytes(msg), [v.market], [v.mint])
        state, _ = execute(v.address_data(1), ops, both=True)
        state, _ = execute(state, [mark(62, 0, 1_000_000)])
        order = opening.trade(0, q)
        opened, _ = execute(state, [order], both=True)
        trade_balance(v, state, opened, order)
        state, _ = execute(opened, [mark(63, 1, price)], 1)
        custody = state[v.vault]
        for t in (1, 2):
            for side, key in enumerate((v.portfolio, v.peer_portfolio)):
                before = state
                state, wire = execute(before, [crank(key, t)], t)
                require(state[v.vault] == custody and read(state[v.market].data, 749) ==
                        read(custody.data, 64, 8), "vault moved")
                require(read(state[v.market].data, 781) == sum(read(state[k].data, 148)
                        for k in (v.portfolio, v.peer_portfolio)), "aggregate principal")
                require(read(state[v.market].data, 797) == sum(max(0, read(state[k].data, 164, signed=True))
                        for k in (v.portfolio, v.peer_portfolio)), "aggregate claims")
                old_args, old = projection(before, key)
                args, new = projection(state, key)
                require(old_args[:2] == args[:2], "position changed")
                rows.append(dict(case=[q, price, t, side], wire=wire, args=args, before=old, after=new))
    return rows


def expected(args, before):
    quantity, basis, k, f = args
    capital, pnl, settled, paid, received, k0, f0, total, positive = before
    denominator = basis * 1_000_000
    price = quantity * (k - k0) // denominator
    funding = quantity * (f - f0) // denominator
    net = pnl + price + funding
    loss = min(capital, max(-net, 0))
    remaining = net + loss
    return [capital-loss, remaining, settled+loss, paid+max(0, -funding),
            received+max(0, funding), k, f, total-loss, positive-max(0, pnl)+max(0, remaining)]


def pack(words):
    return b"".join(int(x).to_bytes(16, "little", signed=x < 0) for x in words)


def replay(rows):
    image = compile_program(ir.encode((HERE / "settle_account.root").read_text()))[0]

    def run(args, before, wanted, *, failure=False):
        state = v.address_data(1)
        state[v.portfolio] = v.Account(10**9, pack(before), v.program)
        ix = v.instruction(pack(args), [v.portfolio], signed=())
        after, err, _, _, inner, _ = v.execute(image, state, [ix], signers=())
        require(not inner and failure == (err is not None), f"unexpected result {err}")
        if not failure:
            require(after[v.portfolio].data == pack(wanted), "projection mismatch")

    flows = set()
    for row in rows:
        args, before, after = row["args"], row["before"], row["after"]
        require(expected(args, before) == after, f"independent arithmetic mismatch {row['case']}")
        run(args, before, after)
        # A second refresh without a new accumulator cannot repeat the flow.
        require(expected(args, after) == after, "reference double charge")
        run(args, after, after)
        flows.add((after[3] > before[3], after[4] > before[4]))
    require(flows == {(False, False), (True, False), (False, True)}, "funding coverage lost")

    # Model-only boundaries exercise residual debt, pre-existing claims, cancellation
    # and overflow. These synthetic cases are separate from the Rust transcripts.
    base = [7, 0, 0, 0, 0, 0, 0, 12, 0]
    for net in (-10, -7, -6, -1, 0, 1, 9):
        for prior in (-1, 0, 3):
            before = base.copy()
            before[1], before[8] = prior, max(0, prior)
            args = [1_000_000, 10**15, net*10**15, 0]
            run(args, before, expected(args, before))
    for args in ([1, 0, 1, 1], [0, 1, 1, 1], [2**127, 1, 3, 0]):
        run(args, base, None, failure=True)
    # Force a late counter overflow after debiting principal.
    late = base.copy()
    late[3] = 2**128-1
    run([1_000_000, 10**15, 0, -10**15], late, None, failure=True)
    print(len(rows), "Rust projections and repeat checks, 21 synthetic transitions, 4 rollbacks")


def main():
    if not __debug__:
        raise SystemExit("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path, nargs="?")
    args = parser.parse_args()
    opening.load_tests(args.artifacts)
    global v
    import initialization_vm as v
    opening.v = v
    prove_accounting()
    data = FIXTURE.read_bytes()
    require(sha256(data).hexdigest() == DIGEST, "unexpected accounting transcript")
    rows = json.loads(data)
    require(len(rows) == 20, "missing projections")
    if args.artifacts:
        require(collect() == rows, "Rust transcript changed")
    replay(rows)


if __name__ == "__main__":
    main()
