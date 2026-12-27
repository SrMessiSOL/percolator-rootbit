"""Compare selector zero on the pinned Lean and generated Rootbit binaries."""

from hashlib import sha256
from itertools import combinations
from pathlib import Path

from rb.checks.check_bundle import check_bundle
from rb.dispatch import bundle
from scale.matrix.lean_init import Case, LiteSVM, cases, execute, require


HERE = Path(__file__).resolve().parent
REFERENCE = "02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf"
SOURCE = (HERE / "init_dex.root").read_text(encoding="utf-8")
ROUTES = [(0, SOURCE)]
ERRORS = {
    "accounts": "NotEnoughAccountKeys",
    "extra_accounts": "InvalidArgument",
    "instruction": "InvalidInstructionData",
    "pda.vault": "InvalidSeeds",
    "signer.dex": "MissingRequiredSignature",
    "signer.payer": "MissingRequiredSignature",
    "mut.dex": "InvalidAccountData",
    "mut.payer": "InvalidAccountData",
    "mut.vault": "InvalidAccountData",
    "owner.dex": "IllegalOwner",
    "owner.mint": "IllegalOwner",
    "size.dex": "InvalidAccountData",
    "size.mint": "InvalidAccountData",
    "target.classic": "IncorrectProgramId",
    "target.system": "IncorrectProgramId",
    "custom.32": "InvalidAccountData",
    "custom.33": "AccountAlreadyInitialized",
    "custom.50": "InvalidInstructionData",
}
ROLES = ("dex", "payer", "mint", "vault", "classic", "system")


def extend(routes, options):
    opts = dict(options)
    errors, local = dict(opts.get("errors", {})), dict(opts.get("handler_errors", {}))
    aliases = {f"alias.{name}.{earlier}": "InvalidAccountData"
               for i, name in enumerate(ROLES) for earlier in ROLES[:i]}
    for key, value in ERRORS.items():
        if key.startswith(("mut.", "signer.", "custom.")):
            aliases[key] = value
        else:
            require(errors.setdefault(key, value) == value, ("conflicting InitDex error", key))
    local[SOURCE] = aliases
    guards = dict(opts.get("header_guards", {}))
    guards[SOURCE] = 1
    opts.update(handler_errors=local, errors=errors, header_guards=guards,
                owner_before_size=True, compact_predicates=True)
    return [*routes, *ROUTES], opts


_, OPTIONS = extend([], dict(decode_first=True, typed_ranges=True, record_bounds=True, register_alloc=True))


def compile_dex():
    image = bundle(ROUTES, **OPTIONS)
    report = check_bundle(ROUTES, image, reads=True, direct_fields=True, fixed_regions=True, **OPTIONS)
    require([tuple(row["selectors"]) for row in report["handlers"]] == [(0,)], "wrong InitDex route")
    writes = report["handlers"][0]["direct_fields"]
    require(all(w["account"] == "dex" for w in writes) and
            [(w["offset"], w["width"]) for w in writes] ==
            [(0, 4), (4, 1), (5, 1), (6, 1), (7, 1), (8, 32), (40, 32), (72, 8)],
            "wrong DEX write coverage")
    return image


def precedence_cases(rent):
    # The wrong-address cases share one replacement key. Combining two
    # creates an alias, which is rejected during ABI decoding.
    priority = [
        ("wrong_vault", "InvalidSeeds"), ("locked", "InvalidAccountData"),
        ("unsigned", "MissingRequiredSignature"), ("foreign", "IllegalOwner"),
        ("used", "AccountAlreadyInitialized"), ("locked_payer", "InvalidAccountData"),
        ("unsigned_payer", "MissingRequiredSignature"), ("locked_vault", "InvalidAccountData"),
        ("foreign_mint", "IllegalOwner"), ("wrong_token", "IllegalOwner"),
        ("unready", "InvalidAccountData"), ("wrong_system", "IncorrectProgramId"),
    ]
    covered = {frozenset(c.flags) for c in cases(rent)}
    for (first, error), (second, _) in combinations(priority, 2):
        if frozenset((first, second)) in covered:
            continue
        if first.startswith("wrong_") and second.startswith("wrong_"):
            error = "InvalidAccountData"
        yield Case(first + " with " + second, error, flags=(first, second))


def measure(image, *, precedence=False):
    reference = (HERE / "fixtures/core-54c7ebe.elf").read_bytes()
    require(sha256(reference).hexdigest() == REFERENCE, "wrong Lean ELF")
    rent = LiteSVM().minimum_balance_for_rent_exemption(165)
    rows = []
    suite = list(cases(rent))
    if precedence:
        suite.extend(precedence_cases(rent))
    for case in suite:
        expected = execute(reference, case, rent)
        actual = execute(image, case, rent)
        ref_cu, cu = expected.pop("cu"), actual.pop("cu")
        require(actual == expected, (case.name, "transaction or state divergence"))
        rows.append(dict(actual, lean_cu=ref_cu, rootbit_cu=cu))
    require(len({(r["before"], r["tx_sha256"]) for r in rows}) == len(rows), "duplicate InitDex case")
    return rows


if __name__ == "__main__":
    binary = compile_dex()
    results = measure(binary)
    print(f"{len(results)} comparisons, {len(binary)} bytes, SHA-256 {sha256(binary).hexdigest()}")
