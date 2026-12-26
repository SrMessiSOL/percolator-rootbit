"""Opt-in V16 admin resolution and principal settlement under static marks."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_multislot as opening
from check_v16_integrated import ERRORS
from rb.dispatch import bundle
from rb.project import source

RUST_TRANSCRIPT = "312a04f66c9a447884735515375338e23ee246a91ebca327f89cd44e9a641014"


def recipe():
    routes = [(tag, source(HERE.parent / "src" / f"{name}_v16.root"))
              for tag, name in [(19, "resolve_market"), (30, "close_resolved")]]
    return routes, dict(outline=True, decode_first=True, allow_extra_accounts=True,
                        errors={**ERRORS, "custom.43": 19, "custom.44": 6})


def environment():
    if not __debug__:
        raise SystemExit("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("artifacts", type=Path, nargs="?")
    parser.add_argument("--reference-only", action="store_true")
    args = parser.parse_args()
    if args.reference_only and not args.artifacts:
        parser.error("a Rust build is required")
    opening.load_tests(args.artifacts)
    import initialization_vm as v
    from check_v16_policy import CONTROL
    opening.v = v
    if args.artifacts:
        assert sha256(v.original).hexdigest() == CONTROL
    return v, args.reference_only


class Transcript:
    def __init__(self, v, recipe, reference_only):
        self.v = v
        routes, options = recipe()
        self.image = v.original if reference_only else bundle(routes, **options)
        self.compare = v.original is not None and not reference_only
        self.digest = sha256()
        self.counts = Counter()
        self.meter = Counter()

    def run(self, label, state, ops, signers=(), slot=3, *, success=True, cpi=0, unix_ts=None):
        got = self.v.execute(self.image, state, ops, signers, slot, unix_ts=unix_ts)
        if self.compare:
            rust = self.v.execute(self.v.original, state, ops, signers, slot, unix_ts=unix_ts)
            if got[:-1] != rust[:-1]:
                for k in state:
                    x, y = got[0][k], rust[0][k]
                    if x != y:
                        if x is None or y is None:
                            print(k, "account present", x is not None, y is not None)
                        else:
                            print(k, [(i, a, b) for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b][:12])
                raise AssertionError((label, "candidate", got[1], "reference", rust[1]))
        after, err, wire, fee, inner, _ = got
        assert len(wire) <= 1232 and len(inner) == cpi and (err is None) == success, (label, err)
        self.counts["commit" if success else "rollback"] += 1
        # Keep compute separate from the strict signed-receipt digest.
        if self.compare:
            outcome = "commit" if success else "rollback"
            self.meter[outcome, "candidate"] += got[-1]
            self.meter[outcome, "rust"] += rust[-1]
            self.meter[outcome, "count"] += 1
            self.meter[outcome, "cheaper"] += int(got[-1] < rust[-1])

        def hashes(accounts):
            return [(str(k), None if a is None else sha256(bytes(a)).hexdigest())
                    for k, a in accounts.items()]

        record = [label, slot, hashes(state), wire.hex(), fee, err, hashes(after),
                  [(i.program_id_index, bytes(i.accounts).hex(), bytes(i.data).hex()) for i in inner]]
        if unix_ts is not None:
            record.append(unix_ts)
        self.digest.update(json.dumps(record, separators=(",", ":")).encode() + b"\n")
        return after

    def finish(self, expected, reference_only):
        result = self.digest.hexdigest()
        print(len(self.image), dict(self.counts), result, flush=True)
        if not reference_only:
            assert result == expected


def close(v, second=False, *, signed=False, wrong_dest=False, fee=0):
    who, p, dest = ((v.other, v.peer_portfolio, v.peer_user) if second
                    else (v.owner, v.portfolio, v.user))
    if wrong_dest:
        dest = v.peer_user if not second else v.user
    return v.Instruction(v.program, b"\x1e" + v.number(fee),
                         [v.Meta(who, signed, False), v.Meta(v.market, False, True),
                          v.Meta(p, False, True), v.Meta(dest, False, True),
                          v.Meta(v.vault, False, True), v.Meta(v.authority, False, False),
                          v.Meta(v.spl, False, False)])


def principal(v, before, after, second):
    value = opening.value
    m, n = (state[v.market].data for state in (before, after))
    p, dest = (v.peer_portfolio, v.peer_user) if second else (v.portfolio, v.user)
    capital = value(before[p].data, 148)
    assert value(after[p].data, 148) == value(after[p].data, 348, 8) == 0
    assert after[p].data[9052] == 0 and value(after[p].data, 340, 8) == value(n, 1059, 8)
    assert value(n, 765) == value(m, 765)
    assert value(m, 749) - value(n, 749) == value(m, 781) - value(n, 781) == capital
    assert value(n, 749) == value(n, 781) + value(n, 765)
    assert value(m, 941, 8) - value(n, 941, 8) == value(before[p].data, 348, 8).bit_count()
    assert v.read(before[v.vault], 64) - v.read(after[v.vault], 64) == capital
    assert v.read(after[dest], 64) - v.read(before[dest], 64) == capital


def main(combined=None):
    v, reference_only = environment()
    suite = Transcript(v, combined or recipe, reference_only)
    bootstrap = suite.image if combined else (v.original or opening.build(
        rust_transfers=True, joined=True, dynamic_market=True, multislot=True, positions=True))
    replay(v, suite, bootstrap)
    suite.finish(RUST_TRANSCRIPT, reference_only)


def replay(v, suite, bootstrap):

    def prepare(state, ops):
        receipt = v.execute(bootstrap, state, ops, [v.signer, v.peer])
        if suite.compare and bootstrap == suite.image:
            ref = v.execute(v.original, state, ops, [v.signer, v.peer])
            assert receipt[:-1] == ref[:-1], "bootstrap differs from Rust"
        assert receipt[1] is None, receipt[1]
        return receipt[0]
    resolve = v.instruction(b"\x13", [v.market])
    for i, (slots, sizes) in enumerate([(1, []), (1, [1000]), (2, [-250000]),
                                      (5, [2500, -7000, 109]), (14, [-1, 9, -5000])]):
        state = v.address_data(slots)
        ops = opening.setup(max(1, len(sizes)))
        state = prepare(state, ops)
        for asset, size in enumerate(sizes):
            state = prepare(state, [opening.trade(asset, size)])
        suite.run(("live", i), state, [close(v)], success=False)
        suite.run(("admin", i), state, [v.instruction(b"\x13", [v.market], signed=[v.other])],
                  [v.peer], success=False)
        resolved = suite.run(("resolve", i), state, [resolve], [v.signer])
        expected = bytearray(state[v.market].data)
        expected[1055], expected[1058] = 0, 1
        for at in (1045, 1059):
            opening.put(expected, at, 3, 8)
        assert resolved[v.market].data == expected
        suite.run(("repeat", i), resolved, [resolve], [v.signer], success=False)
        suite.run(("dest", i), resolved, [close(v, wrong_dest=True)], success=False)
        suite.run(("atomic", i), state, [resolve, close(v), close(v, True, wrong_dest=True)],
                  [v.signer], success=False, cpi=1)
        for reverse in (False, True):
            step = resolved
            for second in (reverse, not reverse):
                nxt = suite.run(("settle", i, reverse, second), step,
                                [close(v, second, fee=2**100 + i)], slot=10, cpi=1)
                principal(v, step, nxt, second)
                step = suite.run(("idempotent", i, reverse, second), nxt, [close(v, second)], slot=11)
                assert all(step[k] == nxt[k] for k in nxt if k != v.PAYER)
            assert opening.value(step[v.market].data, 781) == 0
            assert opening.value(step[v.market].data, 941, 8) == 0


if __name__ == "__main__":
    main()
