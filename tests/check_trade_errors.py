"""Opt-in V16 position profile with role-specific repeated-account errors."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_positions import IMAGE as HISTORICAL
from check_settlement import environment, opening
from check_v16_integrated import link_recipe
from rb.dispatch import bundle

RUST = "5ef7322ffa56b374326604298d8f56a54df0a9abe66ccc957ec063227460c9c5"
CANDIDATE = "33cdb3cbf0f03018c91c19ebc53c856f6d784340aa76b00a49d52ba73c84c3e2"
IMAGE = "a7074532ccc7425e533afefb7e6a74558c8d086168bd5a2d129ad6249905352a"
ROLES = ("signer_a", "signer_b", "market", "a", "b")
PAIRS = tuple(combinations(range(5), 2))
# Market/portfolio pairs vary with account length. Keep those on the
# generic rejection rather than claiming one constant error matches Rust.
UNRESOLVED = {(2, 3), (2, 4)}


def baseline():
    return link_recipe(rust_transfers=True, joined=True, dynamic_market=True,
                       multislot=True, positions=True)


def recipe():
    routes, options = baseline()
    for tag, src in routes:
        roles = tuple(line.split()[1] for line in src.splitlines() if line.startswith("account "))
        if tag == 6:
            assert roles == ROLES
        else:
            assert set(roles).isdisjoint(("signer_a", "signer_b", "a", "b"))
    errors = options["errors"]
    errors["alias.b.a"] = 9
    errors["alias.signer_b.signer_a"] = 8
    for role in ("a", "b", "market"):
        for signer in ("signer_a", "signer_b"):
            errors[f"alias.{role}.{signer}"] = "IncorrectProgramId"
    assert "alias" not in errors
    return routes, options


def custom(index, code):
    return f"TransactionErrorInstructionError(({index}, Tagged(InstructionErrorCustom({code}))))"


def fieldless(code):
    return f"TransactionErrorInstructionError((7, Fieldless({code})))"


def expected(capacity, pair):
    if pair == (3, 4):
        return custom(7, 9)
    if pair == (0, 1):
        return custom(7, 8)
    if pair in UNRESOLVED:
        return fieldless("InvalidAccountData" if capacity < 5 else "AccountBorrowFailed")
    return fieldless("IncorrectProgramId")


def snapshot(state):
    return [(str(key), sha256(bytes(account)).hexdigest()) for key, account in state.items()]


def record(digest, label, state, result):
    after, err, wire, fee, inner, _ = result
    calls = [(ix.program_id_index, bytes(ix.accounts).hex(), bytes(ix.data).hex()) for ix in inner]
    row = [label, snapshot(state), wire.hex(), fee, err, snapshot(after), calls]
    digest.update(json.dumps(row, separators=(",", ":")).encode() + b"\n")


def run(v, image, reference_only):
    transcript, control, counts = sha256(), sha256(), Counter()

    def step(label, state, instructions, signers, rust_error, *, mismatch=False, cpi=3):
        result = v.execute(image, state, instructions, signers)
        wanted = custom(7, 2) if mismatch and not reference_only else rust_error
        assert result[1] == wanted, (label, result[1], wanted)
        assert len(result[2]) <= 1232 and len(result[4]) == cpi
        if v.original and not reference_only:
            reference = v.execute(v.original, state, instructions, signers)
            assert reference[1] == rust_error, (label, reference[1], rust_error)
            assert reference[0] == result[0] and reference[2:5] == result[2:5], label
            assert (reference[1] != result[1]) == mismatch
        else:
            # Offline, bind every shared field and the recorded Rust error
            # to the Rust digest. Keep candidate errors in their own digest.
            reference = (result[0], rust_error, *result[2:])
        record(control, label, state, reference)
        record(transcript, label, state, result)
        counts[label[0]] += 1

    for capacity in range(1, 33):
        state = v.address_data(capacity)
        active = min(capacity, 14)
        setup = opening.setup(active, insurance=100_000)
        alias = v.instruction(b"\x01", [v.market, v.market])
        step(("InitPortfolio", capacity), state, [setup[0], alias], [v.signer], custom(2, 2), cpi=0)
        for reverse in (False, True):
            accounts = [v.owner, v.other, v.market, v.portfolio, v.peer_portfolio]
            if reverse:
                accounts = [v.other, v.owner, v.market, v.peer_portfolio, v.portfolio]
            payload = opening.trade(active-1, -999_999 if reverse else 1_000_001).data
            signers = [v.signer, v.peer]

            def trade(keys):
                return [*setup, v.instruction(payload, keys[2:], signed=keys[:2])]

            step(("valid", capacity, reverse), state, trade(accounts), signers, None)
            for pair in PAIRS:
                first, second = pair
                repeated = accounts.copy()
                repeated[second] = repeated[first]
                pending = pair in UNRESOLVED
                label = ("variable" if pending else "stable", capacity, reverse, pair)
                step(label, state, trade(repeated), signers, expected(capacity, pair), mismatch=pending)
    assert counts == {"InitPortfolio": 32, "valid": 64, "stable": 512, "variable": 128}
    assert control.hexdigest() == RUST
    print(dict(counts), "transcript", transcript.hexdigest(), flush=True)
    return transcript.hexdigest()


def main():
    v, reference_only = environment()
    if reference_only:
        print("pinned Rust reference")
        assert run(v, v.original, True) == RUST
        return
    previous, options = baseline()
    assert sha256(bundle(previous, **options)).hexdigest() == HISTORICAL
    routes, options = recipe()
    image = bundle(routes, **options)
    print("positions with pair-specific errors", len(image), sha256(image).hexdigest(), flush=True)
    digest = run(v, image, False)
    assert sha256(image).hexdigest() == IMAGE
    assert digest == CANDIDATE
    print("608 matches, 128 known market/portfolio error differences with exact rollback")


if __name__ == "__main__":
    main()
