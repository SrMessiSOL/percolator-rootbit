"""Cross-check experimental initialization against the pinned v16 program in LiteSVM."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / 'tests'))
from check_v16_integrated import ERRORS, build as build_integrated, portfolio_source
from rb.dispatch import bundle
from rb.project import source

if not __debug__:
    raise SystemExit("Run with assertions enabled")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('artifacts', type=Path)
parser.add_argument('--validator', type=Path)
parser.add_argument('--growth', action='store_true',
                    help='use the v4 experimental grow + zero_tail support and Rootbit InitMarket')
parser.add_argument('--strict', action='store_true', help='exit 1 if any reference difference remains')
if Path(sys.argv[0]).stem == 'check_joined':
    parser.add_argument('--dynamic-market', action='store_true',
                        help='initialize variable-sized markets and check the remaining trade boundary')
args = parser.parse_args()
# Historical fixtures resolve argv[1] at import time.
saved = sys.argv
sys.argv = [saved[0], str(args.artifacts)]
from check_v16 import (
    original, Account, LiteSVM, Meta, Instruction, Transaction, FailedTransactionMetadata,
    market, portfolio, user, vault, mint, token, owner, authority, program, payer, signer, system,
    spl, number,
)
from check_v16_extended import peer, other, peer_portfolio, peer_user, init_message
from solders.compute_budget import set_compute_unit_limit
sys.argv = saved

assert sha256(original).hexdigest() == '8c1d180ec7a0a37edb07069615e33e26659998452c0cbc0f4f4e9b22351bc961'
MAX = 2**64 - 1
N = 9419
PAYER = payer.pubkey()
LIMIT = 1_400_000


def build():
    path = BASE / 'src' / 'init_portfolio_v16.root'
    routes = [(1, portfolio_source(path, growth=args.growth))]
    errors = {**ERRORS, 'custom.39': 2, 'custom.40': 24, 'custom.41': 5}
    return bundle(routes, outline=True, errors=errors, decode_first=True, allow_extra_accounts=True)


def address_data(n):
    return {
        PAYER: Account(10**10, b'', system),
        owner: Account(10**9, b'', system), other: Account(10**9, b'', system),
        mint: Account(10**9, bytes(36) + number(2_000_000_000, 8) + bytes([6, 1]) + bytes(36), spl),
        market: Account(10**9, bytes(1190 + 1797 * n), program),
        portfolio: Account(10**9, bytes(N), program),
        peer_portfolio: Account(10**9, bytes(N), program),
        user: Account(10**9, token(mint, owner, 10**9), spl),
        peer_user: Account(10**9, token(mint, other, 10**9), spl),
        vault: Account(10**9, token(mint, authority, 0), spl),
    }


def instruction(data, write, read=(), signed=(owner,)):
    return Instruction(program, data, [Meta(k, True, False) for k in signed]
                       + [Meta(k, False, True) for k in write]
                       + [Meta(k, False, False) for k in read])


def execute(elf, state, instructions, signers=(signer,), slot=0, limit=LIMIT):
    vm = LiteSVM()
    vm.warp_to_slot(slot)
    vm.add_program(program, elf)
    for k, v in state.items():
        vm.set_account(k, v)
    tx = Transaction.new_signed_with_payer(
        [set_compute_unit_limit(limit), *instructions], PAYER, [payer, *signers], vm.latest_blockhash())
    result = vm.send_transaction(tx)
    failed = isinstance(result, FailedTransactionMetadata)
    info = result.meta() if failed else result
    current = {k: vm.get_account(k) for k in state}
    assert current[PAYER] == Account(state[PAYER].lamports - info.fee(), b'', system)
    if failed:
        assert current == {**state, PAYER: current[PAYER]}
    inner = [i.instruction() for group in info.inner_instructions() for i in group]
    return current, str(result.err()) if failed else None, bytes(tx), info.fee(), inner, info.compute_units_consumed()


def read(a, at):
    return int.from_bytes(a.data[at:at+8], 'little')


def patch(a, at, data):
    assert at + len(data) <= len(a.data)
    return Account(a.lamports, a.data[:at] + data + a.data[at + len(data):], a.owner)


def expected(state, result, dest, wallet, slot):
    m = state[market]
    idx = read(m, 456) or 1
    # Independent byte specification from the Rust repr(C) structures.
    changed = patch(patch(m, 456, number(idx + 1, 8)), 949, number(read(m, 949) + 1, 8))
    assert changed == result[market], [(i, a, b) for i, (a, b) in enumerate(zip(changed.data, result[market].data)) if a != b][:24]
    base = bytearray(max(N, len(state[dest].data)))
    base[:11] = number(0x5045524356313600, 8) + bytes([16, 0, 2])
    base[16:148] = bytes(market) + bytes(dest) + bytes(wallet) + number(1114113, 4) + bytes(wallet)
    base[340:348] = number(max(slot, read(m, 1045)), 8)
    for i in range(16):
        off = 356 + i * 144 + 30
        base[off:off + 8] = number(10**15, 8)
    base[9411:9419] = number(idx, 8)
    assert result[dest] == Account(state[dest].lamports, bytes(base), program), [
        (i, a, b) for i, (a, b) in enumerate(zip(base, result[dest].data)) if a != b][:24]
    assert result == {**state, PAYER: result[PAYER], dest: result[dest], market: changed}

def lifecycle(open_binary, funding_binary, n, fee, delta, validate):
    """Separate ELF calls. The reference executes tag 6 in both histories."""
    setup = instruction(init_message(n, fee), [market], [mint])
    reference, error, *_ = execute(original, address_data(n), [setup])
    assert error is None
    if args.growth:
        from check_init_market import build as market_program
        a, b = (execute(elf, address_data(n), [setup]) for elf in (original, market_program(n)))
        assert a[:-1] == b[:-1] and b[1] is None
        candidate = b[0]
    else:
        candidate = reference.copy()

    def pair(elf, ins, signers, success=True):
        nonlocal candidate, reference
        ref = execute(original, reference, [ins], signers)
        got = execute(elf, candidate, [ins], signers)
        assert ref[:-1] == got[:-1], (n, fee, delta, ins.data[0], ref[1], got[1])
        assert (got[1] is None) == success, (ins.data[0], got[1])
        assert len(got[4]) == int(ins.data[0] in (3, 9))
        candidate, reference = got[0], ref[0]

    for wallet, dest, account in [(signer, portfolio, user), (peer, peer_portfolio, peer_user)]:
        k = wallet.pubkey()
        before = candidate
        pair(open_binary, instruction(b'\1', [market, dest], signed=[k]), [wallet])
        expected(before, candidate, dest, k, 0)
        validate(1, candidate, dest)
        pair(funding_binary, instruction(b'\3' + number(500_000_000),
                                        [market, dest, account, vault], [spl], [k]), [wallet])
    pair(funding_binary, instruction(b'\x09' + number(100_000), [market, user, vault], [spl]), [signer])

    def trade(size):
        data = b'\6' + number(n - 1, 2) + number(size) + number(1_000_000, 8) + number(fee, 8)
        return instruction(data, [market, portfolio, peer_portfolio], signed=[owner, other])

    pair(original, trade(0), [signer, peer], success=False)
    pair(original, trade(delta), [signer, peer])
    for k, qty in ((portfolio, delta), (peer_portfolio, -delta)):
        data = candidate[k].data
        assert read(candidate[k], 348) == 1 and data[356] == 1
        assert int.from_bytes(data[357:361], 'little') == n - 1
        assert data[369] == int(qty < 0)
        assert int.from_bytes(data[370:386], 'little', signed=True) == qty
        validate(6, candidate, k)


def independent_test():
    """Ticket serials allocated from an unrelated registry with dirty or short storage."""
    code = source(BASE / 'tests' / 'issue_ticket.root')
    if args.growth:
        anchor = 'require ticket.live == 0 else 16'
        assert code.count(anchor) == 1
        code = code.replace(anchor, anchor + '\nzero_tail(ticket)')
    ticket = bundle([(71, code)], decode_first=True)
    op = instruction(bytes([71]), [market, portfolio])
    lengths = (0, 1, 80, 81, 82, 88, 89, 10241) if args.growth else (0, 1, 81)
    for length in lengths:
        state = address_data(1)
        state[market] = Account(10**9, number(42, 8), program)
        state[portfolio] = Account(10**9, (b'\0' + bytes([0xf1]) * length)[:length], program)
        after, err, *_ = execute(ticket, state, [op])
        assert err is None, err
        seats = b''.join(number(7, 2) + number(i, 2) + bytes(4) + number(42 + i, 8) for i in (1, 2, 3))
        data = b'\1' + bytes(owner) + seats + bytes(max(0, length - 81))
        assert after[portfolio] == Account(10**9, data, program)
        assert after[market] == Account(10**9, number(45, 8), program)
        assert execute(ticket, state, [op, op])[1] is not None
    print("ticket issues and double-issue rollbacks", len(lengths), "each")


def checks(binary, output):
    rows = []

    def case(label, state, steps, accept, *, gap=None, **opts):
        ref, got = [execute(elf, state, steps, **opts) for elf in (original, binary)]
        assert (ref[1] is None) == accept, (label, ref[1])
        assert not ref[4] and not got[4]
        assert ref[2:5] == got[2:5]
        same = ref[:-1] == got[:-1]
        rows.append((label, ref[1] or 'ok', got[1] or 'ok', ref[-1], got[-1], same))
        if gap is not None:
            print('known difference', label, ref[1], got[1])
            assert not same and (got[1] is None) == gap, (label, ref[1], got[1])
            statuses = {
                'oversize': (None, 'InstructionErrorCustom(5)'),
                'short-market': ('InstructionErrorCustom(3)', 'InstructionErrorCustom(5)'),
                'budget-fixed': ('ProgramFailedToComplete', None),
                'budget-growth': (None, 'ProgramFailedToComplete'),
            }
            for err, fragment in zip((ref[1], got[1]), statuses[label], strict=True):
                assert (err is None if fragment is None else fragment in err), (label, err)
            if ref[1] is None:
                expected(state, ref[0], portfolio, owner, opts.get('slot', 0))
        else:
            assert same, (label, ref[1], got[1], ref[-1], got[-1])
        if got[1] is None:
            expected(state, got[0], portfolio, owner, opts.get('slot', 0))
        return got[0]

    op = instruction(b'\1', [market, portfolio])
    for n in (1, 2, 5):
        setup = instruction(init_message(n), [market], [mint])
        state, error, *_ = execute(original, address_data(n), [setup])
        assert error is None
        extra = tuple(N + i for i in (1, 7, 8, 9, 257, 10240)) if args.growth else ()
        for length in (0, 8, 16, N - 1, N, *extra):
            st = {**state, portfolio: Account(10**9, bytes([0xa5]) * length, program)}
            after = case(f'dirty-{n}-{length}', st, [op], True, slot=17)
            case(f'repeat-{n}-{length}', after, [op], False, slot=18)

    for label, off, width, value, ok in [
        ('legacy', 456, 8, 0, True), ('id41', 456, 8, 41, True),
        ('id-overflow', 456, 8, MAX, False), ('id-last', 456, 8, MAX-1, True),
        ('count-overflow', 949, 8, MAX, False), ('group', 464, 32, 1, False),
        ('stale', 152, 8, 20, False), ('fresh', 152, 8, 21, True),
        ('ahead-of-clock', 1045, 8, 33, True), ('mode', 1058, 1, 1, False),
        ('bad-mode', 1058, 1, 4, False), ('max-slots', 498, 4, 6, False),
        ('magic', 0, 8, 0, False), ('version', 8, 2, 17, False), ('kind', 10, 1, 2, False),
        ('max-assets', 496, 2, 0, False), ('wrong-fee', 566, 8, 10001, False),
    ]:
        case(label, {**state, market: patch(state[market], off, number(value, width))}, [op], ok, slot=20)
    for label, signed, wm, wp in [('unsigned', False, True, True),
                                  ('readonly-market', True, False, True),
                                  ('readonly-portfolio', True, True, False)]:
        meta = [Meta(owner, signed, False), Meta(market, False, wm), Meta(portfolio, False, wp)]
        case(label, state, [Instruction(program, b'\1', meta)], False, signers=[signer] if signed else [])
    for name, k in [('market', market), ('portfolio', portfolio)]:
        st = {**state, k: Account(10**9, state[k].data, system)}
        case(f'wrong-owner-{name}', st, [op], False)
    for count in range(3):
        partial = Instruction(program, b'\1', op.accounts[:count])
        case(f'accounts-{count}', state, [partial], False, signers=[signer] if count else [])
    case('extra', state, [instruction(b'\1', [market, portfolio], [other])], True)
    case('double-init', state, [op, op], False)
    case('growth-rollback', {**state, portfolio: Account(10**9, b'', program)}, [op, op], False)
    for length in (8, 16):
        st = {**state, portfolio: Account(10**9, number(0x5045524356313600, 8) + bytes(length-8), program)}
        case(f'initialized-{length}', st, [op], False)
    case('bad-input', state, [instruction(b'\1\0', [market, portfolio])], False)
    case('empty-input', state, [instruction(b'', [market, portfolio])], False)
    case('alias-market', state, [instruction(b'\1', [market, market])], False)
    case('low-budget', state, [op], False, limit=5000)
    # Document capacity, error-order and resource boundaries separately.
    case('oversize', {**state, portfolio: Account(10**9, bytes([0xff])*(N+1), program)},
         [op], True, gap=None if args.growth else False)
    case('short-market', {**state, market: Account(10**9, bytes(32), program)}, [op], False, gap=False)
    case('budget-fixed', state, [op], False, limit=25000, gap=True)
    case('budget-growth', {**state, portfolio: Account(10**9, b'', program)}, [op],
         True, limit=50000, gap=False)
    report = 'init-portfolio-growth.csv' if args.growth else 'init-portfolio.csv'
    with (output / report).open('w', newline='') as stream:
        table = csv.writer(stream)
        table.writerow(('case', 'reference', 'candidate', 'reference_cu', 'candidate_cu', 'equal'))
        table.writerows(rows)
    assert len(rows) == (104 if args.growth else 68)
    print('open comparisons', len(rows), 'matched', sum(int(r[5]) for r in rows),
          'differences', sum(not r[5] for r in rows))
    return all(r[5] for r in rows)


def main():
    binary = build()
    print('standalone', len(binary), sha256(binary).hexdigest())
    digest = ('5d48515ffb6524717ef13bad2b81df22643f564c769e6f4dd1d3716fbe92511c' if args.growth else
              'dd3bc5cb3115d5ed9dff5e1885a8de69b0737a71a66a76beb60e0769ae88bcb4')
    assert sha256(binary).hexdigest() == digest
    independent_test()
    equal = checks(binary, args.artifacts)
    funding = build_integrated()
    assert sha256(funding).hexdigest() == 'fe241167255bc449bb13b4f7ab3455c3909dbdf0cd8ad56fe335cd6a6187819f'
    records = bytearray()

    def validate(tag, state, target):
        m, p = state[market].data, state[target].data
        records.extend(struct.pack('<BII', tag, len(m), len(p)) + m + p)

    for n in (1, 2, 5):
        for fee, delta in ((0, 1_000_000), (30, -1_000_000)):
            lifecycle(binary, funding, n, fee, delta, validate)
    print('six lifecycles with separate ELFs and upstream first trades')
    if args.validator:
        checked = subprocess.run([str(args.validator.resolve())], input=records, check=True, stdout=subprocess.PIPE)
        result = checked.stdout.decode().strip()
        assert result == 'validated open=12 trade=12'
        print(result)
    else:
        print('upstream host post-state checks skipped')
    if args.strict and not equal:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
