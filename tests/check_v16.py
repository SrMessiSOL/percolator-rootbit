from check_transfers import (
    sys,
    root,
    base,
    Account,
    LiteSVM,
    Meta,
    Instruction,
    Transaction,
    FailedTransactionMetadata,
    market,
    portfolio,
    user,
    vault,
    mint,
    token,
    owner,
    authority,
    program,
    payer,
    signer,
    system,
    key,
    Key,
    ata,
    spl,
    number,
)
from pathlib import Path

out = Path(sys.argv[1])
from toolchain import use_rootbit, snapshot
use_rootbit()
original = (out / "v16-sbf/percolator_prog.so").read_bytes()
keys = [market, portfolio, user, vault]


def initial(n):
    return [
        Account(10**9, snapshot(f"{name}{n}.bin"), program)
        for name in ("market", "portfolio")
    ] + [Account(10**9, token(mint, who, qty), spl) for who, qty in [(owner, 1000), (authority, 0)]]


def run(binary, state, tag, amount, case="", *, limit=None, vm=None, repeat=1):
    vm = LiteSVM() if vm is None else vm
    if case == "stale":
        vm.warp_to_slot(20)
    vm.add_program(program, binary)
    if case == "callee_failure":
        from rb.sbpf import Assembler, elf

        stub = Assembler()
        stub.finish(77)
        vm.add_program(spl, elf(stub.encode_linked()[0]))
    vm.set_account(payer.pubkey(), Account(10**10, b"", system))
    vm.set_account(owner, Account(10**7, b"", system))
    actual = list(keys)
    if case == "wrong_ata":
        actual[-1] = key(81)
    if case == "secondary":
        actual[-1] = Key.find_program_address([bytes(authority), bytes(spl), bytes(key(31))], ata)[
            0
        ]
    for k, a in zip(actual, state):
        vm.set_account(k, a)
    metas = [Meta(owner, case != "unsigned", False)] + [
        Meta(k, False, case != "readonly" + str(i)) for i, k in enumerate(actual)
    ]
    if tag == 4:
        metas.append(Meta(key(82) if case == "wrong_pda" else authority, False, False))
    metas.append(Meta(spl, False, False))
    ix = Instruction(program, bytes([tag]) + number(amount), metas)
    if type(repeat) is not int or repeat < 1:
        raise ValueError("invalid instruction count")
    instructions = [ix] * repeat
    if limit is not None:
        from solders.compute_budget import set_compute_unit_limit
        instructions.insert(0, set_compute_unit_limit(limit))
    tx = Transaction.new_signed_with_payer(
        instructions,
        payer.pubkey(),
        [payer] if case == "unsigned" else [payer, signer],
        vm.latest_blockhash(),
    )
    res = vm.send_transaction(tx)
    failed = isinstance(res, FailedTransactionMetadata)
    meta = res.meta() if failed else res
    inner = [i.instruction() for group in meta.inner_instructions() for i in group]
    accounts = [vm.get_account(k) for k in actual]
    if failed:
        assert accounts == state
    else:
        assert len(inner) == repeat * int(amount != 0)
        for ix in inner:
            assert tx.message.account_keys[ix.program_id_index] == spl
            assert bytes(ix.data) == bytes([3]) + number(amount, 8)
            assert [tx.message.account_keys[i] for i in ix.accounts] == (
                [user, actual[3], owner] if tag == 3 else [actual[3], user, authority]
            )
    assert vm.get_account(payer.pubkey()).lamports == 10**10 - meta.fee()
    assert vm.get_account(owner) == Account(10**7, b"", system)
    return (
        accounts,
        str(res.err()) if failed else None,
        (inner, bytes(tx), meta.fee()),
        meta.compute_units_consumed(),
    )


def build(*, outline=True, insurance=False):
    from rb.dispatch import bundle
    from rb.project import source

    routes = [(3, "deposit"), (4, "withdraw")]
    if insurance:
        routes.append((9, "top_up_insurance"))
    return bundle(
        [
            (i, source(base.parent / "src" / (name + "_v16.root")))
            for i, name in routes
        ],
        **({"outline": True} if outline else {}),
        errors={
            "custom.37": 15,
            "custom.38": 27,
            "custom.31": 1,
            "custom.32": 4,
            "custom.33": "InvalidAccountData",
            "custom.34": 14,
            "custom.35": 17,
            "custom.36": 18,
            "custom.30": 25,
            "custom.18": 11,
            "custom.17": 21,
            "custom.24": 9,
            "custom.25": 8,
            "custom.26": 16,
            "custom.27": 10,
            "custom.28": 12,
            "custom.29": 3,
            "custom.22": 21,
            "custom.23": 14,
            "size.portfolio": 5,
            "size.market": 5,
            "size.user": 11,
            "size.custody": 11,
            "owner.user": 11,
            "owner.custody": 11,
            "pda.custody": 12,
            "pda.custody.authority": 12,
            "pda.authority": "InvalidArgument",
            "owner.market": "IncorrectProgramId",
            "owner.portfolio": "IncorrectProgramId",
            "signer.owner": 6,
            **{"mut." + str(k): 7 for k in ("market", "portfolio", "user", "custody")},
        },
    )


def mutate(state, i, off, data):
    result = list(state)
    a = result[i]
    result[i] = Account(a.lamports, a.data[:off] + data + a.data[off + len(data) :], a.owner)
    return result


def replay(binary, directory=None):
    if not __debug__:
        raise RuntimeError("assertions required")
    import hashlib

    print("bytes", len(original), len(binary))
    print("SHA256", hashlib.sha256(original).hexdigest(), hashlib.sha256(binary).hexdigest())
    failures = []
    costs = {3: [], 4: []}
    count = 0
    attempts = {3: 0, 4: 0}
    case_costs = []
    rows = []
    for n in (1, 2, 5):
        state = initial(n)

        def compare(st, tag, amt, case=""):
            nonlocal count
            count += 1
            attempts[tag] += 1
            a, b, c, d = run(original, st, tag, amt, case)
            w, x, y, z = run(binary, st, tag, amt, case)
            rows.append((count, n, tag, amt, case or "sequence", b or "ok", d, z))
            if n == 1 and (tag, amt) in [(3, 100), (4, 7)] and not case:
                print("sample", tag, amt, d, z)
            if (a, b, c) != (w, x, y):
                failures.append((n, tag, amt, case, b, x, a == w, c == y))
            elif not b:
                costs[tag].append((d, z))
                case_costs.append((z - d, n, tag, amt, case, d, z))
            return a

        for tag, amt in [
            (3, 0),
            (4, 0),
            (3, 100),
            (4, 7),
            (4, 94),
            (3, 1),
            (4, 94),
            (3, 1000),
            (3, 1),
            (4, 1000),
            (3, 2**64),
            (4, 2**64),
        ]:
            state = compare(state, tag, amt)
        state = compare(state, 3, 100)
        for tag in (3, 4):
            import random

            rng = random.Random(n * 100 + tag)
            for _ in range(12):
                compare(state, tag, rng.randrange(0, 200 if tag == 4 else 1200), "random")
            for amount in (1, 2, 99, 100, 101, 900, 901, 2**64 - 1, 2**128 - 1):
                compare(state, tag, amount, "bound")
            for j in (0, 1):
                for delta in (-1, 1):
                    a = state[j]
                    tmp = list(state)
                    tmp[j] = Account(
                        a.lamports, a.data[:-1] if delta < 0 else a.data + b"x", a.owner
                    )
                    compare(tmp, tag, 7, f"length{j}_{delta}")
                tmp = list(state)
                tmp[j] = Account(a.lamports, a.data, system)
                compare(tmp, tag, 7, f"owner{j}")
            for case, i, off, data in [
                ("last_bit", 1, 348, number(32768, 8)),
                ("extra_leg", 1, 356 + 144 * 15, b"\x01"),
                ("version", 0, 8, b"x"),
                ("kind", 1, 10, b"x"),
                ("mode", 0, 1058, b"\x01"),
                ("group", 1, 16, bytes(32)),
                ("capacity", 0, 745, number(0, 4)),
                ("active", 1, 348, number(1, 8)),
                ("closing", 1, 9057, b"\x01"),
                ("fee_ok", 1, 308, number(-3)),
                ("pnl", 1, 164, number(100)),
            ]:
                compare(mutate(state, i, off, data), tag, 7, case)
            for case, off, data in [
                ("hidden", 386, bytes(8)),
                ("claim", 9273, number(2)),
                ("receipt", 9305, b"\x01"),
                ("provenance", 112, bytes(4)),
                ("spent", 212, number(1)),
                ("reserved", 180, number(1)),
                ("positive_fee", 308, number(1)),
            ]:
                compare(mutate(state, 1, off, data), tag, 7, case)
            if tag == 4:
                st = mutate(state, 0, 80, bytes(key(31)))
                for index in (2, 3):
                    st = mutate(st, index, 0, bytes(key(31)))
                compare(st, tag, 7, "secondary")
            for case, flags in [
                ("canceled", bytes([0, 0, 1])),
                ("final", bytes([1, 1, 0])),
                ("pending", bytes([1, 0, 0])),
                ("conflict", bytes([1, 1, 1])),
            ]:
                entry = flags + number(1, 8) + bytes(4) + state[0].data[1702:1710]
                compare(mutate(state, 1, 9057, entry), tag, 7, case)
            for case, st in [
                ("unsigned", mutate(state, 1, 116, bytes(32))),
                ("mint_and_funds", mutate(state, 2, 0, bytes(32))),
                ("wallet_and_funds", mutate(state, 1, 116, bytes(32))),
            ]:
                compare(st, tag, 1500, case)
            for off in (348, 9057):
                compare(mutate(state, 1, off, b"\x01"), tag, 0, "zero_engine")
            for off in (2660, 2664, 2672, 8931):
                compare(mutate(state, 1, off, b"\x01"), tag, 7, f"domain{off}")
            source = mutate(state, 1, 2664, number(1, 8) + number(1))
            compare(source, tag, 7, "bound")
            compare(mutate(source, 0, 2281, number(1)), tag, 7, "source")
            backed = mutate(mutate(state, 0, 2281, number(1)), 0, 2441, number(0))
            for slot in (0, 1, 31):
                st = mutate(backed, 1, 2660 + slot * 196 + 4, number(1, 8) + number(1))
                compare(st, tag, 7, f"packed{slot}")
                compare(st, tag, 0, f"zero_packed{slot}")
                compare(
                    mutate(st, 1, 2660 + slot * 196 + 188, number(1, 8)), tag, 7, f"last_word{slot}"
                )
            for off in (765, 845, 861, 877, 893, 909, 925, 1037, 1100):
                value = 10**12 if off == 893 else 1
                compare(mutate(state, 0, off, number(value, 8)), tag, 7, f"market{off}")
            for special in ["wrong_ata", "callee_failure"] + (["wrong_pda"] if tag == 4 else []):
                compare(state, tag, 7, special)
            for threshold in (19, 20, 21):
                compare(mutate(state, 0, 152, number(threshold, 8)), tag, 7, "stale")
            leg = mutate(
                mutate(mutate(state, 1, 348, number(1, 8)), 1, 356, b"\x01"), 1, 361, number(1, 8)
            )
            for case, off, data in [
                ("long", 14, number(1)),
                ("short", 14, number(-1)),
                ("underweight", 14, number(2)),
                ("leg_ok", 86, number(1)),
                ("leg_bad_weight", 86, number(0)),
                ("leg_epoch", 78, number(99, 8)),
                ("leg_id", 5, number(99, 8)),
            ]:
                position = mutate(mutate(leg, 1, 442, number(1)), 1, 356 + off, data)
                compare(position, tag, 7, case)
            loss = mutate(mutate(state, 1, 164, number(-3)), 0, 973, number(1, 8))
            compare(loss, tag, 7, "real_loss")
            for case in ["unsigned"] + ["readonly" + str(i) for i in range(4)]:
                compare(state, tag, 7, case)
            for case, i, off, data in [
                ("wallet", 1, 116, bytes(32)),
                ("id", 1, 48, bytes(32)),
                ("mint", 2, 0, bytes(32)),
                ("user", 2, 32, bytes(32)),
                ("delegate", 3, 72, bytes([1])),
                ("custody", 3, 32, bytes(32)),
                ("magic", 0, 0, bytes(8)),
                ("capital", 1, 148, number(5)),
                ("cert", 1, 9052, bytes([1])),
                ("loss", 1, 164, number(-3)),
                ("fee", 1, 308, number(-99)),
            ]:
                compare(mutate(state, i, off, data), tag, 7, case)
    print(count, "attempts", attempts, "mismatches", len(failures))
    assert count == 687 and len(costs[3]) == 146 and len(costs[4]) == 115
    for k, v in costs.items():
        print(k, len(v), [(min(col), max(col)) for col in zip(*v)])
    print("slowest delta", max(case_costs), "higher CU", sum(item[0] > 0 for item in case_costs))
    for f in failures:
        print(f[1:4], str(f[4])[-20:], str(f[5])[-20:], f[6:])
    if failures:
        sys.exit(1)
    if directory is not None:
        import csv
        with (directory / "v16-pairs.csv").open("w", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(("id", "capacity", "tag", "amount", "case", "status", "original", "candidate"))
            writer.writerows(rows)


if __name__ == "__main__":
    replay(build(outline="--private-code" not in sys.argv), out if "--report" in sys.argv else None)
