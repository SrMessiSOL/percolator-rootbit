"""Exercise a single runtime-sized InitMarket ELF against Rust or its frozen observations."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_init_market import execute, message, scenarios
from check_v16_integrated import ERRORS, load_tests
from rb.dispatch import bundle
from rb.project import source

CAPACITIES = (1, 2, 5, 14, 17, 18, 24, 32)
HEADER, STRIDE = 1190, 1797
# Captured by running check(original) directly on the pinned Rust ELF.
RUST_TRANSCRIPT = "38512a3b247fc93f186c77a2b604cdb295f89e58d1dbef4881e8551cb23ee385"


def build():
    code = source(HERE.parent / "src" / "init_market_dynamic_v16.root")
    errors = {**ERRORS, "custom.39": 2, "owner.mint": 10}
    return bundle([(0, code)], outline=True, errors=errors, decode_first=True, allow_extra_accounts=True)


def expected_market(msg, allocation, slot):
    """Build every byte from the V16 wire message, account keys and clock."""
    from check_v16 import Account, market, mint, number, owner, program

    assert len(msg) == 219 and msg[0] == 0
    active = int.from_bytes(msg[1:3], "little")
    assert 1 <= active <= min(allocation, 14)
    price, now = msg[19:27], number(slot, 8)
    raw = bytearray(HEADER + allocation * STRIDE)
    raw[:16] = number(0x5045524356313600, 8) + number(65552, 8)
    raw[16:80] = bytes(owner) + bytes(mint)
    raw[112:128] = msg[203:219]
    raw[144:152] = msg[83:91]
    raw[168:176] = now
    raw[248:272] = price + now + number(600, 8)
    raw[280:288] = price
    raw[456:496] = number(1, 8) + bytes(market)
    raw[496:502] = msg[1:3] + number(active, 4)
    # Engine wire order differs from instruction order.
    raw[502:574] = msg[27:59] + msg[3:19] + msg[59:83]
    raw[574:670] = msg[91:131] + msg[139:163] + msg[131:139] + msg[163:187]
    raw[670:702] = number(1, 8) + msg[187:203] + number(10_000, 8)
    raw[710:718] = number(8_000, 8)
    raw[734:749] = bytes([1]) * 11 + number(allocation, 4)
    raw[1013:1021] = number(active + 1, 8)
    raw[1037:1053] = now * 2
    for i in range(allocation):
        start = HEADER + STRIDE * i
        profile = memoryview(raw)[start:start + 512]
        profile[24:152] = bytes(owner) * 4
        profile[168:192] = price + now + number(600, 8)
        profile[200:208] = price
        profile[216:224] = now
        profile[368:400] = bytes(owner)
        if i < active:
            asset = memoryview(raw)[start + 512:start + STRIDE]
            asset[:8] = asset[947:955] = asset[1044:1052] = number(i + 1, 8)
            asset[16:49] = bytes([2]) + price * 3 + now
            asset[49:81] = number(10**15) * 2
            asset[739:755] = asset[923:939] = number(10**12)
    return Account(10**9, bytes(raw), program)


def cases():
    # Reuse all historical exact-size checks and explicitly recover the five
    # larger layouts that failed when each binary was bound to one capacity.
    for capacity in CAPACITIES:
        for name, msg, data, slot, case, accept in scenarios(capacity):
            yield (capacity, name), msg, data, slot, case, accept
            if name == "dirty":
                image = expected_market(msg, capacity, slot)
                yield (capacity, "reinit"), msg, image.data, slot + 1, "", False
    for capacity in range(1, 33):
        yield (capacity, "sweep"), message(1), bytes(HEADER + STRIDE * capacity), 0, "", True
    invalid = [0, 15, HEADER - 1, HEADER, HEADER + 1]
    invalid += [HEADER + STRIDE * n + shift for n in (1, 17, 18, 32) for shift in (-1, 1)]
    for size in invalid:
        yield (size, "bad_size"), message(1), bytes([0xAB]) * size, 9, "", False


def check(binary, reference=None):
    transcript = sha256()
    counts = Counter()
    seen = set()
    for key, msg, data, slot, case, accept in cases():
        assert key not in seen, key
        seen.add(key)
        got = execute(binary, msg, data, slot, case)
        if reference is not None:
            ref = execute(reference, msg, data, slot, case)
            assert got[:-1] == ref[:-1], (key, got[0], ref[0])
        else:
            ref = got
        error, after, wire, fee, _ = ref
        assert (not error) == accept, (key, error)
        if accept:
            assert after == expected_market(msg, key[0], slot), key
        if key[1] == "dirty":
            print("capacity", key[0], "candidate CU", got[-1],
                  "reference CU", ref[-1] if reference is not None else "offline")
        counts["commits" if accept else "rollbacks"] += 1
        # Freeze the input coordinates and exact signed results independently of CU.
        row = (key, slot, case, sha256(data).hexdigest(), wire.hex(), fee, error,
               sha256(bytes(after)).hexdigest())
        transcript.update(json.dumps(row, separators=(",", ":")).encode() + b"\n")
    print("observations", len(seen), dict(counts), "sha256", transcript.hexdigest())
    assert counts == {"commits": 80, "rollbacks": 336}
    return transcript.hexdigest()


def precedence(binary, reference=None):
    """Record compound faults separately. Both programs must reject and roll back."""
    image = expected_market(message(1), 1, 0).data
    controls = (
        ("short_mint_owner", message(1), bytes(HEADER - 1), "mint_owner", 10, 5),
        ("short_fee", message(1, fee=10001), bytes(HEADER - 1), "", 14, 5),
        ("partial_initialized", message(1), image[:HEADER + 1], "", 2, 2),
        ("short_initialized", message(1), image[:HEADER - 1], "", 5, 5),
        ("initialized_price", message(1, price=0), image, "", 14, 14),
    )
    differences = []
    for key, msg, raw, flag, rust_status, rb_status in controls:
        got = execute(binary, msg, raw, 0, flag)
        assert got[0] == f"TransactionErrorInstructionError((0, Tagged(InstructionErrorCustom({rb_status}))))", key
        if reference is not None:
            ref = execute(reference, msg, raw, 0, flag)
            assert ref[0] == f"TransactionErrorInstructionError((0, Tagged(InstructionErrorCustom({rust_status}))))", key
            assert ref[1:-1] == got[1:-1], key
        if rust_status != rb_status:
            differences.append((key, rust_status, rb_status))
    print("compound rejections", len(controls), "differences (case, Rust, Rootbit)", differences)
    return differences


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path, nargs="?", help="directory with v16-sbf/percolator_prog.so")
    parser.add_argument("--strict", action="store_true", help="fail on known compound error differences")
    args = parser.parse_args()
    load_tests(args.artifacts)
    from check_v16 import original
    from check_v16_policy import CONTROL

    if args.artifacts is not None:
        assert sha256(original).hexdigest() == CONTROL
    binary = build()
    print("dynamic InitMarket", len(binary), "bytes", sha256(binary).hexdigest(), flush=True)
    assert sha256(binary).hexdigest() == "df71a4b1c0e99246dc692e4110afb1f4c5ae19d421bd520858f168a7487c9b94"
    assert check(binary, original) == RUST_TRANSCRIPT
    if precedence(binary, original) and args.strict:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
