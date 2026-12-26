"""Replay transfer and budget controls against observations captured solely from Rust."""
import argparse
from base64 import b64decode, b64encode
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_v16_integrated import build, edge_inputs, load_tests
from check_v16_contract import ORIGINAL, aggregate_cases, cases, expected_accounts, inputs
from transfer_vm import Account, run

FIXTURES = HERE.parent / "fixtures"
GUARDED = "fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f"
COMPAT = "3b80266ad0a3376f8b2129023a701fbe52393a98983b934123889281d513a522"


def vectors(states):
    for matrix in (cases, aggregate_cases):
        for group, name, tag, amount, state, flag in inputs(states, matrix):
            yield (group, name, tag, amount, None), state, flag
    for label, tag, limit, state in edge_inputs(states["insured"]):
        yield ("edges", label, tag, 7, limit), state, ""


def observe(binary, key, state, flag):
    _, _, tag, amount, limit = key
    accounts, error, (inner, wire, fee), cu = run(binary, state, tag, amount, flag, limit=limit)
    expected = state if error else expected_accounts(state, tag, amount)
    assert accounts == expected, ("post-state", key)
    # Hash the same fields as the live comparison. CU stays outside equivalence.
    values = (key, flag, [bytes(a).hex() for a in state], wire.hex(), fee, error,
              [bytes(a).hex() for a in accounts],
              [(i.program_id_index, bytes(i.accounts).hex(), bytes(i.data).hex()) for i in inner])
    digest = sha256(json.dumps(values, separators=(",", ":")).encode()).hexdigest()
    return digest, error, cu


def mixed(binary, snapshots=None):
    """Use all five accounts and retain ordered, grouped CPIs with invocation depth."""
    import check_v16_integrated as suite
    from check_write_invariants import prefixes, check_write, negative_controls
    capture_mode = snapshots is None
    results = {}
    commits = rejects = mutations = 0
    for n in (1, 2, 5):
        if capture_mode:
            start = [*dict(suite.extended.history(n))["insured"], suite.ledger.ledger(bytes(176) + b"keep?")]
        else:
            start = [Account.from_bytes(zlib.decompress(b64decode(a, validate=True)))
                     for a in snapshots[str(n)]["inputs"]]
        states = {(): start}
        digests = []
        for name, seq, failure in prefixes(suite.cross_scenarios()):
            wire, error, after, inner, fee, _ = suite.transact(binary, start, seq)
            calls = [[(i.program_id_index, bytes(i.accounts).hex(), bytes(i.data).hex(), depth)
                      for i, depth in group] for group in inner]
            record = [wire.hex(), error, [bytes(a).hex() for a in after], calls, fee]
            digest = sha256(json.dumps(record, separators=(",", ":")).encode()).hexdigest()
            if not capture_mode:
                assert snapshots[str(n)]["receipts"][len(digests)] == digest, (n, name, seq, error)
            digests.append(digest)
            if failure is None:
                assert not error, (n, name, error)
                before = states[seq[:-1]]
                check_write(before, after, seq[-1])
                mutations += negative_controls(before, after, seq[-1])
                states[seq] = after
                commits += 1
            else:
                assert "((" + str(failure) + "," in error and after == start
                rejects += 1
        if not capture_mode:
            assert len(digests) == len(snapshots[str(n)]["receipts"])
        results[str(n)] = {"inputs": [b64encode(zlib.compress(bytes(a))).decode() for a in start],
                           "receipts": digests}
    assert (commits, rejects, mutations) == (150, 138, 750)
    print("mixed prefixes", commits, "commits", rejects, "rollbacks", mutations, "mutations detected")
    return results


def capture(directory, destination):
    """Explicit offline refresh to a NEW folder. A candidate never supplies expectations."""
    load_tests(directory)
    from check_v16 import original
    from check_v16_extended import history
    if sha256(original).hexdigest() != ORIGINAL:
        raise ValueError("wrong Rust reference")
    states = dict(history(2))
    data = {name: [b64encode(zlib.compress(bytes(a))).decode() for a in accounts]
            for name, accounts in states.items()}
    lines = []
    for key, state, flag in vectors(states):
        digest, _, cu = observe(original, key, state, flag)
        lines.append(json.dumps([*key, digest, cu], separators=(",", ":")))
    assert len(lines) == 788
    prefixes = mixed(original)
    destination.mkdir()
    (destination / "rust-prefixes.json").write_text(json.dumps(prefixes, indent=2) + "\n", newline="\n")
    (destination / "rust-states.json").write_text(json.dumps(data, indent=2) + "\n", newline="\n")
    (destination / "rust-observations.jsonl").write_text("\n".join(lines) + "\n", newline="\n")


def regression(compat, joined=False, dynamic_market=False):
    binary = build(rust_transfers=compat, joined=joined, dynamic_market=dynamic_market)
    expected = (COMPAT if compat else GUARDED) if not joined else (
        "e87ac75f481d7aa2f2da2404d94f50dbb4c598c6155ab6669bb0ef6402989b1f")
    if dynamic_market:
        expected = "60e6af7cc003be1dbadc60acf1c05ec8dcfb2914410d4c9ce262e00faf3d72a3"
    assert sha256(binary).hexdigest() == expected, "ELF changed"
    profile = "joined" if joined else "rust-transfers" if compat else "guarded"
    check_observations(binary, compat, "dynamic" if dynamic_market else profile)


def check_observations(binary, compat, profile):
    """Replay an already identified image, including the exact historical failure set."""
    data = json.loads((FIXTURES / "rust-states.json").read_text())
    states = {name: [Account.from_bytes(zlib.decompress(b64decode(a, validate=True)))
                     for a in accounts] for name, accounts in data.items()}
    lines = (FIXTURES / "rust-observations.jsonl").read_text().splitlines()
    observed = set()
    counts = Counter()
    # Match the exact original mismatch set, never a quota of allowed failures.
    known = {}
    if not compat:
        for name, code in (("both_group", 16), ("high_capital", 13), ("total_low", 13)):
            for tag, amount in ((3, 0), (3, 7), (4, 7)):
                known[("aggregate", name, tag, amount, None)] = (
                    f"TransactionErrorInstructionError((0, Tagged(InstructionErrorCustom({code}))))")
    for span, limit in ((109, None), (139, None), (949, 1400000), (1179, 1400000)):
        for tag in (3, 4):
            known[("edges", f"span-{span}", tag, 7, limit)] = None
    for (key, state, flag), line in zip(vectors(states), lines, strict=True):
        *record, digest, ref_cu = json.loads(line)
        assert list(key) == record and key not in observed, key
        observed.add(key)
        actual, error, cu = observe(binary, key, state, flag)
        if key in known:
            assert actual != digest and error == known[key], (key, error)
            if key[0] == "edges":
                assert cu < ref_cu == (key[4] or 200000), key
            counts[key[0]] += 1
        else:
            assert actual == digest, ("Rust mismatch", key, error)
            counts["strict"] += 1
    assert len(observed) == 788 and counts["strict"] == 788 - len(known)
    print(profile, dict(counts), "out of", len(observed))
    mixed(binary, json.loads((FIXTURES / "rust-prefixes.json").read_text()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", nargs=2, type=Path, metavar=("ARTIFACTS", "NEW_DIRECTORY"))
    parser.add_argument("--joined", action="store_true", help="also check the experimental opening image")
    parser.add_argument("--dynamic-market", action="store_true", help="also check runtime market dispatch")
    args = parser.parse_args()
    if args.capture:
        capture(*args.capture)
    else:
        load_tests(None)
        regression(False)
        regression(True)
        if args.joined:
            regression(True, joined=True)
        if args.dynamic_market:
            regression(True, joined=True, dynamic_market=True)
