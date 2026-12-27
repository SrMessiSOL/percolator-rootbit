"""Signed budget sweep for the paired recovery controls, outside equality counts."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_recover_exit as exits
from budget_compat import Plan, assess, compare_limits
from check_settlement import Transcript, close, environment, opening

RUST = "e23f93739ca143f4482ff35ff6bb780e508c24a1176e1a2dd35ce415eb0e895e"
LIMITS = (1_400_000, 1_100_000)
# First initial count with a generic failure at the signed limit.
BOUNDARIES = {1_400_000: (10, 13), 1_100_000: (8, 11)}

# Independent Rust measurements for the ceiling and exact rechecks. Each
# digest covers the complete frame, including the newly signed wire bytes.
PROPOSALS = {11: 1_290_053, 12: 1_400_000}
RECHECKS = {
    (11, 1_400_000): (1_172_775, "73aff0aa0d4a30a390fb05298cb28752418e69cab9b5b65fd39673737b452cb8"),
    (11, 1_290_053): (1_172_775, "d05d13cf3806de542d8cf4aef0bc03b3408c5c025df69e413822d72d3c0a3ab7"),
    (12, 1_400_000): (1_295_916, "997a9b55a9a6b0898fc8574f51529a7a7a5d6922c0b8c578cb6756df76d48b46"),
    (13, 1_400_000): (1_400_000, "ba5b64b23e94ee3e9118cb930882a4f991162188f525b3166f5bcb1fb9ffcec0"),
    (14, 1_400_000): (1_400_000, "2a013a078ec9d2854bec2cb4ce605071c550cfd1b01f2d123cd204297181abd0"),
}
# Independent Rust frames at the observed transition and one CU below.
# The lower limit still reaches both token invocations before rollback.
EDGES = {
    (11, 1_172_775): "4e2d20181198bf5d98fbc1899156afd38b7576746a0aae06a07f1dbf8d91f506",
    (11, 1_172_774): "01c08a40adb68f14c0529a0bb7cdc5a732584524934001ee27911e5a06b05ba1",
    (12, 1_295_916): "ef211da222e4c02cdbdd651023c819e4ee86d921a0f2ee931fa4f1e042fa7af7",
    (12, 1_295_915): "55f4f1777a65657263211d02b6ee998d0e3820e71f8e3013a3b4b1ca7e578f81",
}


def repeated(index):
    return f"TransactionErrorInstructionError(({index}, Tagged(InstructionErrorCustom(18))))"


def full_meter_abort(index):
    return f"TransactionErrorInstructionError(({index}, Fieldless(ProgramFailedToComplete)))"


def account_hashes(accounts):
    return [(str(k), sha256(bytes(a)).hexdigest()) for k, a in accounts.items()]


def frame(before, receipt):
    after, err, wire, fee, inner, _ = receipt
    return [account_hashes(before), wire.hex(), fee, err, account_hashes(after),
            [(i.program_id_index, bytes(i.accounts).hex(), bytes(i.data).hex()) for i in inner]]


def metered(receipt):
    after, err, wire, fee, inner, units = receipt
    return after, err, (inner, wire, fee), units


def encode(data):
    return json.dumps(data, separators=(",", ":")).encode()


def transfers(v, result):
    # Account indices differ between single- and dual-payout messages.
    keys = v.Transaction.from_bytes(result[2]).message.account_keys
    return [(keys[ix.program_id_index], [keys[k] for k in ix.accounts], bytes(ix.data)) for ix in result[4]]


def same(v, left, right):
    assert left.keys() == right.keys()
    assert all(left[k] == right[k] for k in left if k != v.PAYER)


def preflight(v, suite, disagreements):
    """Exercise the paired planner only after validating the signed transcript."""
    assert len(disagreements) == 18
    plans, checked, edges = Counter(), Counter(), Counter()
    for n, name, initial, state, ops, slot, rust, candidate in disagreements:
        original = v.Transaction.from_bytes(rust[2])

        def wire(limit):
            # Keep the same application instructions and blockhash. These
            # transactions require only the deterministic fixture payer.
            tx = v.Transaction.new_signed_with_payer(
                [v.set_compute_unit_limit(limit), *ops], v.PAYER, [v.payer],
                original.message.recent_blockhash)
            assert (bytes(tx) == rust[2]) == (limit == initial)
            return bytes(tx)

        assert wire(initial) == candidate[2]
        attempts = []

        def left(limit):
            if limit == initial:
                return metered(rust)
            assert name == "payouts" and initial < limit <= v.LIMIT
            attempts.append(limit)
            units, digest = RECHECKS[n, limit]
            if v.original is not None:
                receipt = v.execute(v.original, state, ops, [], slot, limit=limit)
            else:
                # Reconstruct the frozen success or rollback with its new
                # signature. The independent digest must match every byte.
                after, err, _, fee, inner, _ = candidate if n in PROPOSALS else rust
                receipt = after, err, wire(limit), fee, inner, units
            assert receipt[2] == wire(limit) and receipt[3] == rust[3]
            assert receipt[-1] == units and (receipt[1] is None) == (n in PROPOSALS)
            assert sha256(encode(frame(state, receipt))).hexdigest() == digest
            checked[n, limit] += 1
            return metered(receipt)

        def right(limit):
            if limit == initial:
                return metered(candidate)
            receipt = v.execute(suite.image, state, ops, [], slot, limit=limit)
            assert receipt[2] == wire(limit) and receipt[3] == candidate[3]
            assert receipt[1] is None and receipt[0] == candidate[0]
            assert transfers(v, receipt) == transfers(v, candidate)
            return metered(receipt)

        retries = []
        expected = Plan("different") if name == "reductions" else Plan("blocked")
        if name == "payouts" and initial < v.LIMIT:
            retries.append(v.LIMIT)
            if n in PROPOSALS:
                expected = Plan("rebuild", PROPOSALS[n])
                retries.append(PROPOSALS[n])
        if suite.image == v.original:
            for limit in retries:
                left(limit)
        else:
            assert not assess(metered(rust), metered(candidate), initial).strict
            plan = compare_limits(left, right, limit=initial)
            assert plan == expected and attempts == retries, (n, name, initial, plan, attempts)
            plans[plan.action] += 1

        if expected.action != "rebuild":
            continue
        # Test a local transition independently of the proposal's headroom.
        # A full meter can accompany either success or a generic abort.
        threshold = RECHECKS[n, v.LIMIT][0]
        assert initial < threshold - 1 < threshold < expected.limit
        for limit in (threshold, threshold - 1):
            succeeds = limit == threshold
            error = None if succeeds else full_meter_abort(2)
            if v.original is not None:
                receipt = v.execute(v.original, state, ops, [], slot, limit=limit)
            else:
                after = candidate[0] if succeeds else rust[0]
                receipt = after, error, wire(limit), rust[3], candidate[4], limit
            assert receipt[2] == wire(limit) and receipt[3] == rust[3]
            assert receipt[1] == error and receipt[-1] == limit
            assert sha256(encode(frame(state, receipt))).hexdigest() == EDGES[n, limit]
            if succeeds:
                assert len(receipt[4]) == 2
                calls = receipt[4]
            else:
                assert receipt[0] == rust[0] and receipt[4] == calls
            if suite.image != v.original:
                verdict = assess(metered(receipt), right(limit), limit)
                assert verdict.strict == succeeds and verdict.candidate_meter is None
                assert verdict.reference_meter == (None if succeeds else "ProgramFailedToComplete")
            edges[n, limit] += 1
    assert set(checked) == RECHECKS.keys() and sum(checked.values()) == 6
    assert edges == Counter(EDGES.keys())
    print("Adjacent payout limits, Rust commits at", {n: RECHECKS[n, v.LIMIT][0] for n in PROPOSALS})
    if suite.image != v.original:
        assert plans == {"different": 12, "blocked": 4, "rebuild": 2}
        print("Separate paired preflight", dict(plans), "new signed limits", PROPOSALS)


def budget(v, suite):
    """Compare full receipts online, or reconstruct the pinned Rust frames offline."""
    assert v.LIMIT == LIMITS[0]
    opening.v = exits.recovery.marks.v = v
    pair = [v.signer, v.peer]
    digest = sha256()
    counts = Counter()
    maxima = Counter()
    disagreements = []
    first = exits.force(v, 0, 51_239, hint=2**64 - 1)
    finish = exits.force(v, 0, 2**128 - 1, swap=True)
    payouts = [close(v), close(v, True)]
    candidate = suite.image != v.original

    def observe(n, name, state, ops, slot, *, limit=v.LIMIT, signers=(), err=None, cpi=0):
        # The reference and candidate use precisely the same signed transaction.
        def run(image):
            return v.execute(image, state, ops, signers, slot, limit=limit)

        reductions, payments = BOUNDARIES[limit]
        index = 0
        if name == "reductions" and n >= reductions:
            index = 3 if n == 10 and limit == v.LIMIT else 2
        if name == "payouts" and n >= payments:
            index = 2
        reference = run(v.original) if v.original is not None else None
        result = run(suite.image) if candidate else reference
        after, error, wire, fee, inner, units = result
        assert len(wire) <= 1232 and 0 < units <= limit
        if error is not None:
            same(v, after, state)
        if candidate or not index:
            assert error == err and len(inner) == cpi, (n, name, limit, error, units)
        if name in ("reductions", "payouts"):
            assert fee == 5000
            maxima[limit, name] = max(maxima[limit, name], units)
            counts[limit, name] += int(bool(index))
        if index:
            # The frozen Rust branches roll back all writes except the payer
            # fee. Only the first of two token transfers was invoked.
            count = int(name == "payouts")
            expected = ({**state, v.PAYER: after[v.PAYER]}, full_meter_abort(index), wire, fee, inner[:count], limit)
            if reference is not None:
                assert reference == expected, (n, name, limit, reference[1], reference[-1])
            assert not signers
            disagreements.append((n, name, limit, state, ops, slot, expected, result))
        else:
            expected = result
            if reference is not None:
                assert reference[:-1] == result[:-1], (n, name, limit, reference[1], error)
        if reference is not None:
            verdict = assess(metered(reference), metered(result), limit)
            assert verdict.strict == (not index or not candidate)
            assert verdict.reference_meter == ("ProgramFailedToComplete" if index else None)
            if candidate:
                assert verdict.candidate_meter is None
                if name in ("reductions", "payouts"):
                    maxima[limit, "delta", name] = max(
                        maxima.get((limit, "delta", name), verdict.delta_cu), verdict.delta_cu)
        frozen = frame(state, expected)
        if n == 14 and limit == v.LIMIT and index:
            message, rust, rootbit = exits.MISMATCHES[name]
            assert sha256(wire).hexdigest() == message and sha256(encode(frozen)).hexdigest() == rust
            if candidate:
                assert sha256(encode(frame(state, result))).hexdigest() == rootbit
        digest.update(encode([n, name, slot, limit, frozen]) + b"\n")
        counts["receipts"] += 1
        return result

    def trade(i, asset):
        size = (100_000 + 51 * i) * (-1 if asset % 2 else 1)
        return opening.trade(asset, size)

    prefix = observe(0, "setup", v.address_data(14), opening.setup(14), 0, signers=pair, cpi=3)[0]
    for n in range(1, 15):
        # Reuse only the public trades on 13, 12, ..., 1. Fork before
        # opening asset zero, always the last physical leg and exit target.
        if n > 1:
            prefix = observe(n, "prefix", prefix, [trade(n - 2, 15 - n)], 0, signers=pair)[0]
        active = observe(n, "target", prefix, [trade(n - 1, 0)], 0, signers=pair)[0]
        enabled = observe(n, "policy", active, [exits.recovery.policy(v)], 0, signers=[v.signer])[0]
        frozen = observe(n, "shutdown", enabled, [exits.recovery.shutdown(v, 0)], 1, signers=[v.signer])[0]
        assert v.read(frozen[v.portfolio], 348) == (1 << n) - 1
        for limit in LIMITS:
            partial = observe(n, "partial", frozen, [first], 5, limit=limit)[0]
            complete = observe(n, "complete", partial, [finish], 5, limit=limit)[0]
            assert v.read(complete[v.market], 941) == 2 * (n - 1)
            observe(n, "repeat", complete, [finish], 5, limit=limit, err=repeated(1))
            observe(n, "reductions", frozen, [first, finish, finish], 5, limit=limit, err=repeated(3))
            if limit == v.LIMIT:
                reduced = complete
                ready = observe(n, "resolve", complete, [exits.stale(v)], 1001)[0]
            else:
                assert reduced == complete
            paid = observe(n, "first", ready, payouts[:1], 1004, limit=limit, cpi=1)
            done = observe(n, "last", paid[0], payouts[1:], 1004, limit=limit, cpi=1)
            assert v.read(done[0][v.market], 941) == 0
            together = observe(n, "payouts", ready, payouts, 1004, limit=limit, cpi=2)
            split = transfers(v, paid) + transfers(v, done)
            assert transfers(v, together) == split[:len(together[4])]
            if together[1] is None:
                same(v, together[0], done[0])
    print("Recovery budget", counts["receipts"], digest.hexdigest(), flush=True)
    for limit in LIMITS:
        for name in ("reductions", "payouts"):
            print(limit, name, "different outcomes", counts[limit, name], "peak CU", maxima[limit, name])
            if suite.compare:
                print("Maximum signed CU delta (Rootbit minus Rust)", maxima[limit, "delta", name])
    assert digest.hexdigest() == RUST
    preflight(v, suite, disagreements)


def main():
    from check_economic import recipe
    v, reference_only = environment()
    budget(v, Transcript(v, recipe, reference_only))


if __name__ == "__main__":
    main()
