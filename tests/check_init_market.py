"""Compare isolated fixed-capacity InitMarket candidates to the V16 reference."""

import argparse
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))


def build(capacity):
    from rb.dispatch import bundle
    from rb.project import source
    from check_v16_integrated import ERRORS

    if not 1 <= capacity <= 17:
        raise ValueError("capacity outside static layout bounds")
    code = source(HERE.parent / "src" / "init_market_v16.root")
    assert code.count("slots:opaque1797") == 1
    code = code.replace("slots:opaque1797", f"slots:opaque{1797 * capacity}")
    errors = {**ERRORS, "custom.39": 2, "owner.mint": 10}
    return bundle([(0, code)], outline=True, errors=errors, decode_first=True, allow_extra_accounts=True)


def execute(binary, msg, data, slot=0, case=""):
    import check_v16 as v

    vm = v.LiteSVM()
    vm.add_program(v.program, binary)
    vm.warp_to_slot(slot)
    assert vm.get_clock().slot == slot
    mint = bytearray(bytes(36) + v.number(2_000_000_000, 8) + bytes([6, 1]) + bytes(36))
    if case == "short_mint":
        mint.pop()
    if case == "long_mint":
        mint.append(0)
    for name, offset, val in (("mint_authority", 0, 2), ("freeze", 46, 2), ("uninitialized", 45, 0),
                              ("mint_flag", 45, 2), ("authority", 0, 1), ("frozen_authority", 46, 1)):
        if case == name:
            mint[offset] = val
    keys = [v.owner, v.market, v.mint]
    accounts = [v.Account(10**9, b"", v.system),
                v.Account(10**9, data, v.system if case == "owner" else v.program),
                v.Account(10**9, bytes(mint), v.system if case == "mint_owner" else v.spl)]
    vm.set_account(v.payer.pubkey(), v.Account(10**9, b"", v.system))
    for key, acc in zip(keys, accounts, strict=True):
        vm.set_account(key, acc)
    signed = case != "unsigned"
    roles = [v.Meta(v.owner, signed, False), v.Meta(v.market, False, case != "readonly"),
             v.Meta(v.mint, False, False)]
    if case == "missing":
        roles.pop()
    if case == "extra":
        vm.set_account(v.key(71), accounts[0])
        roles.append(v.Meta(v.key(71), False, False))
    ix = v.Instruction(v.program, msg, roles)
    tx = v.Transaction.new_signed_with_payer([ix], v.payer.pubkey(), [v.payer, v.signer] if signed else [v.payer],
                                             vm.latest_blockhash())
    result = vm.send_transaction(tx)
    failed = isinstance(result, v.FailedTransactionMetadata)
    meta = result.meta() if failed else result
    assert not any(meta.inner_instructions())
    assert vm.get_account(v.payer.pubkey()) == v.Account(10**9 - meta.fee(), b"", v.system)
    after = [vm.get_account(k) for k in keys]
    assert after[0] == accounts[0] and after[2] == accounts[2]
    if failed:
        assert after == accounts
    if case == "extra":
        assert vm.get_account(v.key(71)) == accounts[0]
    return (str(result.err()) if failed else "", after[1], bytes(tx), meta.fee(),
            meta.compute_units_consumed())


def message(assets, **changes):
    from check_v16_extended import init_message

    names = ("hmin hmax price floor initial mm im max_fee fee liquidation cap minimum move dt "
             "funding lifetime settlements closes close_lifetime atoms maintenance").split()
    data = bytearray(init_message(assets))
    pos = 3
    for i, name in enumerate(names):
        width = 16 if i in (3, 4, 10, 11, 19, 20) else 8
        if name in changes:
            data[pos:pos + width] = changes.pop(name).to_bytes(width, "little")
        pos += width
    assert not changes and pos == len(data) == 219
    return bytes(data)


def scenarios(capacity):
    count = min(capacity, 14)
    size = 1190 + capacity * 1797
    clean = bytes(size)
    dirty = bytes([0xAB]) * size
    msg = message(count)
    yield "clean", msg, clean, 0, "", True
    yield "dirty", msg, dirty, 1234, "", True
    yield "extended", message(1, hmin=1, hmax=10**12, price=10**12, floor=17, initial=39,
                              fee=27, max_fee=123, move=100, dt=2, lifetime=30, funding=1,
                              settlements=2, closes=3, close_lifetime=5, atoms=2**80, maintenance=10**36), dirty, 71, "", True
    for case in ("unsigned", "readonly", "owner", "short_mint", "long_mint", "uninitialized",
                 "mint_flag", "mint_authority", "freeze", "mint_owner", "missing",
                 "authority", "frozen_authority", "extra"):
        yield case, msg, dirty, 9, case, case in ("authority", "frozen_authority", "extra")
    for label, bad in (("empty", b""), ("short", msg[:-1]), ("long", msg + b"\x00"),
                       ("no_slots", message(0)), ("too_many", message(15))):
        yield label, bad, dirty, 0, "", False
    if capacity < 14:
        yield "insufficient_space", message(capacity + 1), dirty, 0, "", False
    for name, bad in (("hmin", 11), ("hmax", 0), ("hmax", 10**12 + 1), ("price", 0),
                      ("price", 10**12 + 1), ("floor", 0), ("initial", 1), ("mm", 10001),
                      ("im", 9999), ("max_fee", 10001), ("fee", 10001), ("liquidation", 10001),
                      ("cap", 10**36 + 1), ("minimum", 1), ("move", 0), ("dt", 0),
                      ("funding", 10001), ("lifetime", 0), ("settlements", 0), ("closes", 0),
                      ("close_lifetime", 0), ("atoms", 0), ("maintenance", 10**36 + 1)):
        yield f"{name}_{bad}", message(count, **{name: bad}), dirty, 1, "", False


def audit_fields(raw, msg, capacity, slot):
    import check_v16 as v

    count = int.from_bytes(msg[1:3], "little")
    price = msg[19:27]
    assert raw[:16] == v.number(0x5045524356313600, 8) + v.number(65552, 8)
    assert raw[16:80] == bytes(v.owner) + bytes(v.mint)
    assert raw[464:496] == bytes(v.market)
    assert raw[496:502] == v.number(count, 2) + v.number(count, 4)
    assert raw[745:749] == v.number(capacity, 4)
    assert raw[749:1013] == bytes(264)
    assert raw[1013:1021] == v.number(count + 1, 8)
    assert raw[1037:1053] == v.number(slot, 8) * 2
    for index in range(capacity):
        start = 1190 + index * 1797
        profile = raw[start:start + 512]
        assert profile[24:152] == bytes(v.owner) * 4 and profile[368:400] == bytes(v.owner)
        assert profile[168:184] == price + v.number(slot, 8)
        engine = raw[start + 512:start + 1797]
        if index < count:
            assert engine[:8] == engine[947:955] == engine[1044:1052] == v.number(index + 1, 8)
            assert engine[17:49] == price * 3 + v.number(slot, 8)
        else:
            assert engine == bytes(1285)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("--mapped-owner", action="store_true", help="require the owner.mint ABI status")
    args = parser.parse_args()
    import check_v16 as v
    from check_v16_policy import CONTROL
    assert sha256(v.original).hexdigest() == CONTROL
    capacities = (1, 2, 5, 14, 17)
    differences = []
    accepted = rejected = 0
    for capacity in capacities:
        candidate = build(capacity)
        print("capacity", capacity, "bytes", len(candidate), "sha256", sha256(candidate).hexdigest())
        cases = list(scenarios(capacity))
        for name, msg, data, slot, case, accept in cases:
            a, b = (execute(elf, msg, data, slot, case) for elf in (v.original, candidate))
            key = (capacity, name)
            assert (not a[0]) == accept == (not b[0]), (key, a[0], b[0])
            assert a[1:-1] == b[1:-1], key
            if a[0] != b[0]:
                print("DIFF", key, a[0], b[0])
                differences.append(key)
                assert a[0] == "TransactionErrorInstructionError((0, Tagged(InstructionErrorCustom(10))))"
                assert b[0] == "TransactionErrorInstructionError((0, Fieldless(InvalidAccountData)))"
            if accept:
                accepted += 1
                audit_fields(b[1].data, msg, capacity, slot)
                if name == "dirty":
                    print("dirty CU", a[-1], b[-1])
                    cases.append(("reinit", msg, b[1].data, slot + 1, "", False))
            else:
                rejected += 1
        # A fixed-size artifact must refuse a valid larger account.
        unhandled = bytes(1190 + 1797 * (capacity + 1))
        assert not execute(v.original, message(1), unhandled)[0]
        assert execute(candidate, message(1), unhandled)[0]
    print("in-scope commits", accepted, "rollbacks", rejected, "error differences", differences)
    print("out-of-scope larger layouts rejected", len(capacities))
    expected = [] if args.mapped_owner else [(n, "mint_owner") for n in capacities]
    assert differences == expected, (differences, expected)


if __name__ == "__main__":
    main()
