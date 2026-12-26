"""Isolated first-fill replay. Use identical real v16 inputs for both ELFs."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_initialization import (
    BASE, ERRORS, args, execute, instruction, init_message, address_data, original,
    market, mint, signer, portfolio, user, peer, peer_portfolio, peer_user, vault,
    owner, other, number, spl, bundle, source, sha256, csv, struct, subprocess,
    build as build_portfolio, build_integrated, Account, program, Meta, Instruction,
)
from check_init_market import build as build_market


def build_fill():
    errors = {**ERRORS, 'custom.42': 26, 'signer.signer_a': 6, 'signer.signer_b': 6,
              'owner.a': 'IncorrectProgramId', 'owner.b': 'IncorrectProgramId',
              'mut.a': 7, 'mut.b': 7, 'alias': 9}
    return bundle([(6, source(BASE / 'src' / 'first_fill_v16.root'))],
                  outline=True, errors=errors, decode_first=True, allow_extra_accounts=True)


def prepare(price, base, amount_a, amount_b, insurance, routes, post):
    state = address_data(1)
    reference = state.copy()

    def step(op, participant):
        nonlocal state, reference
        ref = execute(original, reference, [op], [participant])
        got = execute(routes[op.data[0]], state, [op], [participant])
        assert ref[1] is None and ref[:-1] == got[:-1], (op.data[0], ref[1], got[1])
        reference, state = ref[0], got[0]
        if op.data[0] == 1:
            m, p = state[market].data, state[op.accounts[2].pubkey].data
            post.extend(struct.pack('<BII', 1, len(m), len(p)) + m + p)

    msg = bytearray(init_message(1, base))
    msg[19:27] = number(price, 8)
    step(instruction(bytes(msg), [market], [mint]), signer)
    for person, account, src, amount in ((signer, portfolio, user, amount_a),
                                         (peer, peer_portfolio, peer_user, amount_b)):
        who = [person.pubkey()]
        step(instruction(bytes([1]), [market, account], signed=who), person)
        step(instruction(bytes([3]) + number(amount), [market, account, src, vault], [spl], who), person)
    if insurance:
        step(instruction(bytes([9]) + number(insurance), [market, user, vault], [spl]), signer)
    return reference, state


def independent():
    billing = bundle([(7, source(BASE / 'src' / 'invoice_rounding.root'))], decode_first=True)
    for units, price, bps in ((1, 1, 1), (372, 101, 175), (2**48, 10**12, 9999)):
        state = address_data(1)
        state[market] = Account(10**9, bytes(32), program)
        op = instruction(bytes([7]) + number(units, 8) + number(price, 8) + number(bps, 8), [market])
        got, err, *_ = execute(billing, state, [op])
        value = (units * price + 999999) // 1000000
        expected = number(value) + number((value * bps + 9999) // 10000)
        assert err is None and got[market].data == expected
    print('independent billing passed')


def privileges(state, ix, candidate):
    for pos in range(5):
        # Remove each required signature or write permission, one at a time.
        metas = [Meta(m.pubkey, m.is_signer and i != pos, m.is_writable and i != pos)
                 for i, m in enumerate(ix.accounts)]
        signed = [k for i, k in enumerate((signer, peer)) if i != pos]
        denied = Instruction(program, ix.data, metas)
        a, b = [execute(elf, state, [denied], signed) for elf in (original, candidate)]
        assert a[1] and a[:-1] == b[:-1], (pos, a[1], b[1])


def replay(candidate, routes, csv_name, *, resize=False):
    rows = []
    post = bytearray()
    for price, base, ca, cb, ins in [(1000000, 30, 500000000, 500000000, 100000),
                                    (1234567, 0, 10000000, 9000000, 0),
                                    (917, 41, 2017007, 7000000, 12345)]:
        reference, state = prepare(price, base, ca, cb, ins, routes, post)
        for size, reported, fee in [(1000001, 9999, 29), (-999999, 1, 31), (1, 10**12, 0),
                                    (-5, 100, 10000), (111, 999999, 100), (-2500000, price, 0),
                                    (0, price, 0), (-2**127, price, 0), (1, 0, 0),
                                    (1, 10**12+1, 0), (1, price, 10001), (10**14, price, 0),
                                    (min(ca, cb) * 1000000 // price + 1, price, 0)]:
            data = bytes([6]) + number(0, 2) + number(size) + number(reported, 8) + number(fee, 8)
            ix = instruction(data, [market, portfolio, peer_portfolio], signed=[owner, other])
            ref = execute(original, reference, [ix], [signer, peer])
            got = execute(candidate, state, [ix], [signer, peer])
            same = ref[:-1] == got[:-1]
            rows.append((price, base, size, reported, fee, ref[1] or 'ok', got[1] or 'ok', ref[-1], got[-1], same))
            if not same:
                print('DIFF', rows[-1], [(str(k), [(i, x, y) for i, (x, y) in enumerate(
                    zip(a.data, got[0][k].data)) if x != y][:8]) for k, a in ref[0].items() if a != got[0][k]])
                continue
            if got[1] is None:
                if size == 1000001:
                    privileges(state, ix, candidate)
                    # Deliberately replay a valid second fill on both post-states.
                    again = execute(original, ref[0], [ix], [signer, peer])
                    repeated = execute(candidate, got[0], [ix], [signer, peer])
                    assert again[1] is None
                    if resize:
                        assert again[:-1] == repeated[:-1]
                    else:
                        assert 'InstructionErrorCustom(14)' in repeated[1]
                notional = (abs(size) * price + 999999) // 1000000
                charge = (notional * max(fee, base) + 9999) // 10000
                m = got[0][market].data
                for k, qty, cap in [(portfolio, size, ca), (peer_portfolio, -size, cb)]:
                    p = got[0][k].data
                    assert int.from_bytes(p[148:164], 'little') == cap - charge
                    assert int.from_bytes(p[370:386], 'little', signed=True) == qty
                    assert int.from_bytes(p[8996:9012], 'little') == notional
                    post.extend(struct.pack('<BII', 6, len(m), len(p)) + m + p)
    with (args.artifacts / csv_name).open('w', newline='') as out:
        writer = csv.writer(out)
        writer.writerow(('effective','base','size','reported','requested','reference','candidate','reference_cu','candidate_cu','equal'))
        writer.writerows(rows)
    print('pairs', len(rows), 'equal', sum(row[-1] for row in rows), 'commits', sum(r[5]=='ok' for r in rows))
    print('15 permission rejections matched, 3 additional valid second fills', 'matched' if resize else 'unsupported')
    assert len(rows) == 39 and sum(r[5]=='ok' for r in rows) == 18
    assert all(row[-1] for row in rows)
    if args.validator:
        checked = subprocess.run([str(args.validator.resolve())], input=post, check=True, stdout=subprocess.PIPE)
        result = checked.stdout.decode().strip()
        assert result == 'validated open=6 trade=36', result
        print(result)
    else:
        print('host checks skipped')
    if args.strict and not resize:
        raise SystemExit('Three valid second fills are outside this experiment')


def main():
    candidate = build_fill()
    print('first fill', len(candidate), sha256(candidate).hexdigest())
    independent()
    funding = build_integrated()
    routes = {0: build_market(1), 1: build_portfolio(), 3: funding, 9: funding}
    replay(candidate, routes, 'first-fill.csv')


if __name__ == '__main__':
    main()
