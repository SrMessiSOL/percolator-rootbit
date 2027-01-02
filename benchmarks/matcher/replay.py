"""Replay signed Op 23 transactions against the stock Lean ELF and a local variant.

Run with Python 3.13 -I. The build and the LiteSVM version are pinned in Actions.
All keys and accounts belong to deterministic, in-memory fixtures.
"""
import csv
from hashlib import sha256
from importlib.metadata import version
import os
from pathlib import Path
from struct import pack_into
import sys

if not __debug__:
    raise RuntimeError("This test needs assertions")
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "lean_core"), os.environ["ROOTBIT_HOME"]]
from solders.account import Account
from solders.litesvm import LiteSVM
from solders.instruction import Instruction
from solders.transaction_status import TransactionErrorInstructionError

import matcher_scale as m
from matcher_cases import ARG, send, SLOT, RENT, responder

REV = "0135f5c79c61e004714d6f171051e82513ccda84"
DIGEST = "17a3bbf84248d6e411e3cca3a27508e8336ef7d54e0439effd6cd6dac4482d07"
PARTS, FACTOR = 10**6, 10**18
OLD = "02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf"


def state(markets, positions, nonce=0, quoted=()):
    """Same economic inputs as matcher_scale, encoded for Records.lean at REV."""
    accounts = m.state(markets, positions, nonce, quoted)
    # 520-byte markets, whole contracts in OI, counts of holders and neutral factors.
    for market, qty in zip(markets, positions, strict=True):
        data = bytearray(accounts[market].data).ljust(520, b"\0")
        count = int(bool(qty))
        pack_into("<QQ", data, 336, count, count)
        pack_into("<3Q", data, 472, FACTOR, FACTOR, m.ZERO)
        accounts[market] = Account(RENT, bytes(data), m.PID)
    # The 136-byte header stays intact. Each 104-byte position tracks its factor.
    # Quantities on positions use millionths of a contract, unlike the wire amount.
    for key in (m.TAKER, m.MAKER):
        old = accounts[key].data
        data = bytearray(136 + 8 * 104)
        data[:136] = old[:136]
        for j in range(8):
            start, end = 136 + 96*j, 136 + 104*j
            if not old[start]:
                continue
            data[end:end+96] = old[start:start+96]
            qty = int.from_bytes(old[start+48:start+56], "little")
            pack_into("<Q", data, end+48, PARTS * qty)
            pack_into("<Q", data, end+96, FACTOR)
        accounts[key] = Account(RENT, bytes(data), m.PID)
    return accounts


def bank(binary, oracle):
    vm = LiteSVM().with_transaction_history(0)
    vm.warp_to_slot(SLOT)
    vm.airdrop(m.PAYER.pubkey(), 10**9)
    vm.add_program(m.PID, binary)
    vm.add_program(m.QUOTE, oracle)
    return vm


def matrix():
    # The original 760 cases (no pre-existing positions).
    for n, count, first, case, turns in m.scenarios():
        yield case, [0]*n, m.orders(n, count, first), turns
    for n in range(1, 17):
        # Keep the buy on the very same account while extending the list.
        yield "same-buy", [0]*n, [100] + [0]*(n-1), (1,)
        # No requested trades but 1 to 8 positions per side must still be checked.
        yield "held", m.orders(n, min(n, 8), 1), [0]*n, (1,)
        if n >= 2:
            # Leave market 1 occupied and trade at the other end.
            yield "held-and-buy", [100] + [0]*(n-1), [0]*(n-1) + [100], (1,)

        # Match the client shape: no optional accounts, zero limits on rows
        # without a trade. Both sides must keep a free slot to open a new leg.
        if n <= 15:
            yield "split-buy", [100]*(n-1) + [0], [0]*(n-1) + [100], (1,)
        yield "split-held", [100]*n, [0]*n, (1,)
        if n <= 8:
            yield "shared-buy", [100]*n, [0]*(n-1) + [100], (1,)
            yield "all-traded", [100]*n, [100]*n, (1,)

    # Carried gains on the first market, a buy on the second. The first is
    # required for both portfolios even though its order quantity is zero.
    for label in CLAIMS:
        yield label, [100, 0], [0, 100], (1,)


CLAIMS = {
    "claims-equal": (12, 12, 12), "claims-different": (16, 8, 12),
    "claims-taker": (24, 0, 12), "claims-maker": (0, 24, 12),
    "claims-empty-pool": (12, 12, 0), "claims-funded": (12, 12, 24),
}


def claim_state(accounts, claims):
    gain_t, gain_m, cash = claims
    market = m.MARKETS[0]
    row = bytearray(accounts[market].data)
    pack_into("<3Q", row, 360, cash, 0, gain_t + gain_m)
    accounts[market] = Account(RENT, bytes(row), m.PID)
    for key, gain in ((m.TAKER, gain_t), (m.MAKER, gain_m)):
        data = bytearray(accounts[key].data)
        pack_into("<Q", data, 136 + 64, gain)
        accounts[key] = Account(RENT, bytes(data), m.PID)


def split_state(markets, positions, nonce=0, quoted=()):
    """Alternating initial positions face external counterparties.
    Both portfolios acquire opposite positions in any newly traded market.
    """
    taker = [q if i % 2 == 0 or (quoted and quoted[i]) else 0 for i, q in enumerate(positions)]
    maker = [q if i % 2 == 1 or (quoted and quoted[i]) else 0 for i, q in enumerate(positions)]
    left = state(markets, taker, nonce, quoted)
    right = state(markets, maker, nonce, quoted)
    left[m.MAKER] = right[m.MAKER]
    for i, market in enumerate(markets):
        if maker[i]:
            left[market] = right[market]
    return left


def check_state(actual, expected, name):
    for key, want in expected.items():
        got = actual[key]
        if got != want:
            offsets = [(i, a, b) for i, (a, b) in enumerate(zip(got.data, want.data)) if a != b]
            raise AssertionError((name, str(key), len(got.data), len(want.data), offsets[:20]))


def replay(banks, fixture, case, initial, orders, turns):
    n = len(orders)
    markets = m.MARKETS[:n]
    if case.startswith("split-"):
        fixture = split_state
    positions = list(initial)
    before = fixture(markets, positions)
    calls, ixs = [], []
    for t, step in enumerate(turns):
        values = [step*q for q in orders]
        ix = m.instruction(markets, values, case == "rollback" and t == 1)
        if case in {"split-buy", "shared-buy", "split-held"} or case in CLAIMS:
            raw = bytearray(ix.data)
            for i, qty in enumerate(values):
                if not qty:
                    pack_into("<Q", raw, 1 + 18*i + 10, 0)
            ix = Instruction(ix.program_id, bytes(raw), ix.accounts)
        ixs.append(ix)
        if case != "ninth":
            calls.append(m.request(t, positions, values))
        positions = [p+v for p, v in zip(positions, values, strict=True)]
    failed = case in {"rollback", "ninth"}
    error = TransactionErrorInstructionError(len(turns)-1, ARG) if failed else None
    expected = before if failed else fixture(markets, positions, len(turns), values)
    if case in CLAIMS:
        claim_state(before, CLAIMS[case])
        claim_state(expected, CLAIMS[case])
    tx = m.signed(ixs, banks[0].latest_blockhash())
    wire = len(bytes(tx))
    assert wire <= m.WIRE
    name = case, n, orders
    results = [send(vm, tx, before, name) for vm in banks]
    for i, (err, cpi, after, cu, other) in enumerate(results):
        assert err == error, (name, i, err, error)
        assert cpi == calls, (name, i, cpi, calls)
        check_state(after, expected, (name, i))
        assert cu > 0 and other == results[0][4], (name, i, cu, other, results[0][4])
    return wire, len(calls), failed, [r[3] for r in results]


def historical(oracle):
    elf = (ROOT / "lean_core/fixtures/core-54c7ebe.elf").read_bytes()
    assert sha256(elf).hexdigest() == OLD
    old = bank(elf, oracle)
    for n, expected in [(1, [5583, 8818]), (16, [22845, 26080])]:
        for count, case in enumerate(["empty", "open"]):
            cu = replay([old], m.state, case, [0]*n, m.orders(n, count, 1), (1,))[-1][0]
            print("historical", n, case, cu)
            assert cu == expected[count], (n, case, cu, expected[count])


def main(paths):
    binaries = [Path(p).read_bytes() for p in paths]
    assert len(binaries) in (1, 2)
    names = ["upstream", "prototype"][:len(paths)]
    assert sha256(binaries[0]).hexdigest() == DIGEST
    assert len(set(binaries)) == len(binaries)
    print("Lean", REV, "solders", version("solders"))
    for label, binary in zip(names, binaries, strict=True):
        print(label, len(binary), sha256(binary).hexdigest())
    oracle = responder(True)
    print("Full-fill matcher SHA-256", sha256(oracle).hexdigest())
    historical(oracle)
    banks = [bank(b, oracle) for b in binaries]
    summary = {}
    data = []
    for j, (case, initial, orders, turns) in enumerate(matrix()):
        wire, calls, failed, cus = replay(banks, state, case, initial, orders, turns)
        n = len(orders)
        active = sum(bool(q) for q in orders)
        first = next((1 if q > 0 else -1 for q in orders if q), 0)
        data.append([case, n, active, first, wire, calls, int(failed), *cus])
        if ((case == "open" and active == first == 1) or case in
                ("empty", "same-buy", "held", "held-and-buy", "split-buy", "split-held", "shared-buy", "all-traded")):
            summary[case, n] = cus
            print(case, n, *cus)
        if j == 759:
            assert sum(r[6] for r in data) == 208 and sum(r[5] for r in data) == 1424
    assert len(data) == 860 and sum(r[6] for r in data) == 208
    with open("measurements.csv", "w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["case", "markets", "orders", "first_direction", "bytes", "cpis",
                    "rejected", *[name + "_cu" for name in names]])
        w.writerows(data)
    lines = ["## Op 23 in LiteSVM", "", "| Program | Order | 1 market | 16 markets | Extra CU |",
             "|---|---|---:|---:|---:|"]
    for i, name in enumerate(names):
        for case in ("empty", "open", "same-buy", "held"):
            a, b = (summary[case, n][i] for n in (1, 16))
            lines.append(f"| {name} | {case} | {a:,} | {b:,} | {b-a:+,} |")
    lines += ["", "### Positions already open", "",
              "| Program | Case | 1 market | Largest count | CU at largest count |",
              "|---|---|---:|---:|---:|"]
    for i, name in enumerate(names):
        for case, n in [("split-buy", 15), ("split-held", 16), ("shared-buy", 8), ("all-traded", 8)]:
            a, b = (summary[case, k][i] for k in (1, n))
            lines.append(f"| {name} | {case} | {a:,} | {n} | {b:,} |")
    lines += ["", "860 signed v0 executions per binary. 652 successes and 208 expected rejections.",
              "The held control varies existing positions with market count. It is a separate workload."]
    if len(names) == 2:
        for tag, rows in [("original matrix", data[:760]), ("supplemental controls", data[760:])]:
            deltas = [r[-1] - r[-2] for r in rows]
            lines += ["", f"{tag} — lower {sum(d < 0 for d in deltas)}, equal {deltas.count(0)}, "
                      f"higher {sum(d > 0 for d in deltas)}, range {min(deltas):+} to {max(deltas):+} CU."]
    report = "\n".join(lines) + "\n"
    print(report)
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
            out.write(report)


if __name__ == "__main__":
    main(sys.argv[1:])
