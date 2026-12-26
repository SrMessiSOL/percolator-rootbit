"""One diagnostic ELF. Preserve every checked source and fixed-capacity guard."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_initialization import (
    args, sha256, address_data, instruction, execute,
    init_message, number, market, mint, portfolio, user, signer, peer, vault, spl, owner,
    other, peer_portfolio, peer_user, original,
)
from check_first_fill import replay, independent
from check_v16_integrated import build


def atomic(candidate, dynamic=False, multislot=False):
    """Setup and first fill together, including rollback after three token calls."""
    differences = []
    cases = [(1, 1_000_001, True), (1, -999_999, True), (1, 0, False),
             (1, 500_000_000, False), (2, 1_000_001, True)]
    if dynamic:
        cases.extend((n, 1_000_001, True) for n in range(3, 33))
    for n, size, expected in cases:
        state = address_data(n)
        steps = [instruction(init_message(min(n, 14), 30), [market], [mint])]
        for who, dest, funds in ((owner, portfolio, user), (other, peer_portfolio, peer_user)):
            steps.append(instruction(bytes([1]), [market, dest], signed=[who]))
            steps.append(instruction(bytes([3]) + number(500_000_000),
                                     [market, dest, funds, vault], [spl], [who]))
        steps.append(instruction(bytes([9]) + number(100_000), [market, user, vault], [spl]))
        data = bytes([6]) + number(0, 2) + number(size) + number(900_000, 8) + number(15, 8)
        steps.append(instruction(data, [market, portfolio, peer_portfolio], signed=[owner, other]))
        if dynamic and size == 1_000_001:
            # Verify the six instruction setup separately on the same two binaries.
            a, b = [execute(elf, state, steps[:-1], [signer, peer]) for elf in (original, candidate)]
            assert a[:-1] == b[:-1] and b[1] is None and len(b[4]) == 3, (n, a[1], b[1])
            print('setup', n, len(b[2]), a[-1], b[-1])
        ref, got = [execute(elf, state, steps, [signer, peer]) for elf in (original, candidate)]
        print('atomic', n, size, len(ref[2]), ref[1], got[1], ref[-1], got[-1])
        assert (ref[1] is None) == expected and len(ref[4]) == 3
        assert ref[2:4] == got[2:4] and len(ref[2]) <= 1232
        if ref[:-1] != got[:-1]:
            differences.append(f"atomic capacity={n} size={size}")
        if n == 1:
            assert ref[:-1] == got[:-1], (n, size, ref[1], got[1])
            if size == 1_000_001:
                # A global alias error cannot currently express a distinct one for tag 6.
                duplicate = instruction(data, [market, portfolio, portfolio], signed=[owner, other])
                a, b = [execute(elf, state, [*steps[:-1], duplicate], [signer, peer])
                        for elf in (original, candidate)]
                assert a[0] == b[0] and a[2:5] == b[2:5]
                assert 'InstructionErrorCustom(9)' in a[1] and 'InstructionErrorCustom(2)' in b[1]
                print('duplicate portfolio, rollback with differing errors', a[1], b[1])
                differences.append("duplicate portfolio")
        elif multislot:
            assert ref[:-1] == got[:-1], (n, size, ref[1], got[1])
        elif dynamic:
            # The first fill still requires one slot. The failure must be at tag 6,
            # after the same three token calls. execute() verifies full rollback.
            assert got[1] == 'TransactionErrorInstructionError((7, Tagged(InstructionErrorCustom(5))))'
            assert got[4] == ref[4]
        else:
            # A real two-slot transaction must succeed in Rust but fail at InitMarket here.
            assert 'InstructionErrorCustom(5)' in got[1] and not got[4]
    return differences


if __name__ == '__main__':
    multislot = args.multislot or args.positions
    dynamic = args.dynamic_market or multislot
    candidate = build(rust_transfers=True, joined=True, dynamic_market=dynamic,
                      multislot=multislot, positions=args.positions)
    print('combined', len(candidate), sha256(candidate).hexdigest())
    stem = 'joined-dynamic' if args.dynamic_market else 'joined'
    expected = ('60e6af7cc003be1dbadc60acf1c05ec8dcfb2914410d4c9ce262e00faf3d72a3' if args.dynamic_market
                else 'e87ac75f481d7aa2f2da2404d94f50dbb4c598c6155ab6669bb0ef6402989b1f')
    if args.positions:
        from check_positions import IMAGE
        stem, expected = 'joined-positions', IMAGE
    elif args.multislot:
        stem = 'joined-multislot'
        expected = '8d5aa3b7ed1b093c3004b246d158b3835eac8106f24a8e0b90727488673f93a1'
    assert sha256(candidate).hexdigest() == expected
    binary = args.artifacts / (stem + '.so')
    if binary.exists():
        assert binary.read_bytes() == candidate, 'Use a fresh output directory for a different binary'
    else:
        binary.write_bytes(candidate)
    independent()
    differences = atomic(candidate, dynamic, multislot)
    replay(candidate, {tag: candidate for tag in (0, 1, 3, 9)}, stem + '-first-fill.csv', resize=args.positions)
    if args.strict and differences:
        raise SystemExit("Strict comparison failed for " + ", ".join(differences))
